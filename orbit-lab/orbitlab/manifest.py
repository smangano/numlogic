"""Immutable inputs to a single-process run, independent of its checkpoint."""

import hashlib
import json
import platform
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Optional, Union

from .analysis import DEFAULT_MAX_BITS
from .comparison import _check_sweep, compare
from .generator import GeneratorConfig, generate_pair
from .pairs import _matches, describe_pair
from .reports import exact_json
from .rules import RULE_FORMAT, Rule, _literal, _unique_fields

MAX_COUNTER = 2**53 - 1
MANIFEST_FORMAT = "orbit-lab.manifest.v1"
EXPORT_FORMAT = "orbit-lab.export.v1"


def _invalid_number(text):
    raise ValueError("run data requires unsigned integers")


def read_json(text):
    """Read exact JSON, including rule literals beyond Python's digit limit."""
    return json.loads(text, object_pairs_hook=_unique_fields, parse_int=_literal,
                      parse_float=_invalid_number, parse_constant=_invalid_number)


def digest(data):
    encoded = exact_json(data, compact=True, sort_keys=True).encode("ascii")
    return hashlib.sha256(encoded).hexdigest()


def runtime():
    # Git may be absent in an unpacked distribution. Always identify the actual
    # Python source, including local edits and excluding unrelated repo changes.
    package = Path(__file__).resolve().parent
    fingerprint = hashlib.sha256()
    for path in sorted(package.glob("*.py")):
        fingerprint.update(path.name.encode("utf-8") + b"\0" + path.read_bytes() + b"\0")
    revision = None
    root = package.parent.parent
    if (root / ".git").exists():
        try:
            revision = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=root, stderr=subprocess.DEVNULL,
                text=True, timeout=5).strip()
        except (OSError, subprocess.SubprocessError):
            pass
    return {"code": {"revision": revision, "source_sha256": fingerprint.hexdigest()},
            "interpreter": platform.python_implementation() + " " + platform.python_version()}


def _counter(value, name, minimum=0):
    if type(value) is not int or not minimum <= value <= MAX_COUNTER:
        raise ValueError(f"{name} must be an integer from {minimum} to {MAX_COUNTER}")


@dataclass(frozen=True)
class RunPlan:
    source: Union[GeneratorConfig, tuple[Rule, Rule]]
    count: int
    cutoff: int
    deadline: int
    small_cutoff: Optional[int] = None
    horizon: Optional[int] = None
    max_bits: int = DEFAULT_MAX_BITS
    max_steps: int = 65_536
    max_seeds: int = 65_536
    focus_seed: Optional[int] = None
    batch_size: int = 1
    evidence_limit: Optional[int] = None
    stop_on_reject: bool = False

    def __post_init__(self):
        _counter(self.count, "count", 1)
        _counter(self.batch_size, "batch_size", 1)
        _counter(self.max_seeds, "max_seeds", 1)
        _counter(self.max_steps, "max_steps")
        horizon = _check_sweep(**self.comparison_args())
        object.__setattr__(self, "horizon", horizon)
        for key, value in self.comparison_args().items():
            if value is not None and key != "stop_on_reject":
                _counter(value, key)
        if self.cutoff - 2 > self.max_seeds:
            raise ValueError("requested seed range exceeds max_seeds per rule")
        if not isinstance(self.source, GeneratorConfig):
            if (not isinstance(self.source, tuple) or len(self.source) != 2 or
                    not all(isinstance(r, Rule) for r in self.source) or self.count != 1):
                raise ValueError("supply a generator or two neighboring rules with count 1")
            describe_pair(*self.source)

    def comparison_args(self):
        return {key: getattr(self, key) for key in (
            "cutoff", "small_cutoff", "deadline", "horizon", "max_bits", "max_steps", "focus_seed",
            "evidence_limit", "stop_on_reject")}

    def manifest(self, origin=None):
        if isinstance(self.source, GeneratorConfig):
            source = {"kind": "generated", "config": self.source.to_dict()}
            # _stream starts a fresh Random per index. There is no shared
            # generator cursor or observation draw to advance between pairs.
            streams = {"scheme": "orbit-lab.indexed.v1", "parent": self.source.seed,
                       "edit": self.source.edit_seed, "observe": self.source.observation_seed}
        else:
            source = {"kind": "supplied", "parent": self.source[0].to_dict(),
                      "child": self.source[1].to_dict()}
            streams = None
        return {"format": MANIFEST_FORMAT, **(runtime() if origin is None else origin),
                "grammar": RULE_FORMAT, "evaluator": "orbit-lab.comparison.v1",
                "source": source, "streams": streams, "count": self.count, "batch_size": self.batch_size,
                "seed_range": [2, self.cutoff], "budgets": {**self.comparison_args(), "max_seeds": self.max_seeds}}

    def evaluate(self, index):
        _counter(index, "index")
        if index >= self.count:
            raise ValueError("proposal index outside the run")
        rules = (generate_pair(self.source, index) if isinstance(self.source, GeneratorConfig)
                 else self.source)
        return compare(*rules, **self.comparison_args())

    @classmethod
    def from_manifest(cls, data):
        """Rebuild the typed plan, retaining the creator's provenance for portable replay."""
        if not isinstance(data, dict) or data.get("format") != MANIFEST_FORMAT:
            raise ValueError(f"expected {MANIFEST_FORMAT}")
        try:
            source = data["source"]
            if source["kind"] == "generated":
                inputs = GeneratorConfig.from_json(exact_json(source["config"]))
            elif source["kind"] == "supplied":
                inputs = tuple(Rule.from_json(exact_json(source[k])) for k in ("parent", "child"))
            else:
                raise ValueError("unsupported run source")
            plan = cls(inputs, data["count"], batch_size=data["batch_size"], **data["budgets"])
            code, interpreter = data["code"], data["interpreter"]
            revision, sha = code["revision"], code["source_sha256"]
            if (not isinstance(interpreter, str) or not interpreter or
                    (revision is not None and not isinstance(revision, str)) or
                    not isinstance(sha, str) or len(sha) != 64 or
                    any(c not in "0123456789abcdef" for c in sha)):
                raise ValueError("invalid run provenance")
        except (KeyError, TypeError) as exc:
            raise ValueError(f"invalid run manifest: {exc}") from exc
        expected = plan.manifest({"code": {"revision": revision, "source_sha256": sha},
                                  "interpreter": interpreter})
        # Earlier v1 manifests always requested complete evidence and both ranges.
        if "evidence_limit" not in data["budgets"] and "stop_on_reject" not in data["budgets"]:
            del expected["budgets"]["evidence_limit"], expected["budgets"]["stop_on_reject"]
        if not _matches(expected, data):
            raise ValueError("inconsistent manifest fields, versions, streams or budgets")
        return plan


def replay_export(document, *, max_seeds=65_536, max_steps=65_536):
    """Check a portable proposal without opening a database or reading source files."""
    if not isinstance(document, dict) or document.get("format") != EXPORT_FORMAT:
        raise ValueError(f"expected {EXPORT_FORMAT}")
    if set(document) != {"format", "manifest", "index", "comparison", "sha256"}:
        raise ValueError("incomplete or unexpected export fields")
    payload = {k: v for k, v in document.items() if k != "sha256"}
    if digest(payload) != document["sha256"]:
        raise ValueError("export checksum mismatch")
    plan = RunPlan.from_manifest(document["manifest"])
    _counter(max_seeds, "max_seeds", 1)
    _counter(max_steps, "max_steps")
    if plan.cutoff - 2 > max_seeds or plan.horizon > max_steps:
        raise ValueError("replay exceeds local --max-seeds or --max-steps")
    report = plan.evaluate(document["index"])
    if not _matches(report, document["comparison"]):
        raise ValueError("replay differs from the exported comparison")
    return {"verified": True, "index": document["index"], "pair_id": report["pair"]["pair_id"],
            "outcome": report["outcome"], "hit": report["hit"]}
