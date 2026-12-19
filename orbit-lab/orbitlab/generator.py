"""One indexed, unsimplified parent and one legal edit per call."""

import json
from dataclasses import dataclass, fields
from random import Random
from types import MappingProxyType
from typing import Mapping, Sequence

from .pairs import BINARY_OPS, SHIFTS, _replace
from .rules import MAX_SHIFT, Rule


GENERATOR_FORMAT = "orbit-lab.generator.v1"
_MAX_INT = 2**53 - 1  # Exact JSON numbers even for binary64 readers.
_MAX_DEPTH = 10  # At most 2,047 nodes in a full binary tree.
_LEAVES = ("x", "literal")
_PRIMITIVES = _LEAVES + BINARY_OPS + SHIFTS + ("parity",)
_EDITS = ("operator", "shift_direction", "shift_amount", "literal")


def _integer(n, field, low=0, high=_MAX_INT):
    if type(n) is not int or not low <= n <= high:
        raise ValueError(f"{field} must be an integer from {low} to {high}")
    return n


def _bounds(values, field, limit):
    if not isinstance(values, (list, tuple)) or len(values) != 2:
        raise ValueError(f"{field} must be [minimum, maximum]")
    lo = _integer(values[0], field, high=limit)
    return lo, _integer(values[1], field, low=lo, high=limit)


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate generator field: {key!r}")
        result[key] = value
    return result


def _unsigned(digits):
    if digits.startswith("-") or len(digits) > 16:
        raise ValueError("expected an unsigned generator integer of at most 16 digits")
    return int(digits)


@dataclass(frozen=True)
class GeneratorConfig:
    seed: int
    edit_seed: int
    observation_seed: int
    max_depth: int
    literal_range: Sequence[int]
    shift_range: Sequence[int]
    weights: Mapping[str, int]
    edits: Sequence[str]

    def __post_init__(self):
        for key in ("seed", "edit_seed", "observation_seed"):
            _integer(getattr(self, key), key)
        _integer(self.max_depth, "max_depth", high=_MAX_DEPTH)
        for key, limit in (("literal_range", _MAX_INT), ("shift_range", MAX_SHIFT)):
            object.__setattr__(self, key, _bounds(getattr(self, key), key, limit))
        if not isinstance(self.weights, Mapping) or any(p not in _PRIMITIVES for p in self.weights):
            raise ValueError("weights must map enabled primitives to positive integers")
        if not any(name in self.weights for name in _LEAVES):
            raise ValueError("weights must enable x or literal for leaves")
        # Canonical order makes JSON object member order irrelevant to all draws.
        weights = {p: _integer(self.weights[p], f"weights.{p}", low=1)
                   for p in _PRIMITIVES if p in self.weights}
        object.__setattr__(self, "weights", MappingProxyType(weights))
        if (not isinstance(self.edits, (tuple, list)) or not self.edits or
                any(kind not in _EDITS for kind in self.edits) or
                len(set(self.edits)) != len(self.edits)):
            raise ValueError("edits must be a nonempty list of distinct allowed edit kinds")
        object.__setattr__(self, "edits", tuple(self.edits))
        if not self.editable_primitives():
            raise ValueError("no legal edit with this depth, primitive set and ranges")

    def editable_primitives(self):
        """Tokens at which a local change is possible, without editing a descendant."""
        enabled = set(self.weights)
        result = set()
        if "literal" in self.edits and self.literal_range[0] < self.literal_range[1]:
            result.add("literal")
        if self.max_depth:
            if "operator" in self.edits and len(enabled.intersection(BINARY_OPS)) >= 2:
                result.update(BINARY_OPS)
            if (("shift_direction" in self.edits and all(p in enabled for p in SHIFTS)) or
                    ("shift_amount" in self.edits and self.shift_range[0] < self.shift_range[1])):
                result.update(SHIFTS)
        return result.intersection(enabled)

    @classmethod
    def from_json(cls, text: str) -> "GeneratorConfig":
        try:
            doc = json.loads(text, object_pairs_hook=_unique, parse_int=_unsigned)
        except RecursionError as exc:
            raise ValueError("generator JSON is nested too deeply") from exc
        if not isinstance(doc, dict) or doc.pop("format", None) != GENERATOR_FORMAT:
            raise ValueError(f"expected generator format {GENERATOR_FORMAT}")
        if doc.keys() != {f.name for f in fields(cls)}:
            raise ValueError("missing or unexpected generator fields")
        return cls(**doc)

    def to_dict(self):
        return {"format": GENERATOR_FORMAT, "seed": self.seed, "edit_seed": self.edit_seed,
                "observation_seed": self.observation_seed, "max_depth": self.max_depth,
                "literal_range": list(self.literal_range), "shift_range": list(self.shift_range),
                "weights": dict(self.weights), "edits": list(self.edits)}


def _stream(kind, seed, index):
    return Random(f"{GENERATOR_FORMAT}/{kind}/{seed}/{_integer(index, 'index')}")


def sample_starts(config: GeneratorConfig, cutoff: int, count: int, *, index: int = 0) -> list[int]:
    """Sample distinct starts in [2, cutoff) without consuming generation draws."""
    _integer(cutoff, "cutoff", low=2)
    _integer(count, "count", high=min(cutoff - 2, 65_536))
    return _stream("observe", config.observation_seed, index).sample(range(2, cutoff), count)


def _pick(rng, weights, choices):
    draw = rng.randrange(sum(weights[p] for p in choices))
    for p in choices:
        draw -= weights[p]
        if draw < 0:
            return p


def generate_pair(config: GeneratorConfig, index: int = 0) -> tuple[Rule, Rule]:
    """Reserve an editable path during growth, then sample one legal substitution."""
    rng = _stream("parent", config.seed, index)
    editable = config.editable_primitives()
    min_depth = 0 if "literal" in editable else 1
    changes = []

    def number(bounds, path, kind):
        lo, hi = bounds
        n = rng.randint(lo, hi)
        if kind in config.edits:
            changes.extend((path, v) for v in (n - 1, n + 1) if lo <= v <= hi)
        return n

    def grow(depth, path, required):
        # A required branch must contain some editable token. This avoids a
        # rejection loop even when the only editable leaf has a tiny weight.
        choices = [p for p in config.weights if
                   (p in _LEAVES or depth > 0) and
                   (not required or p in editable or (p not in _LEAVES and depth > min_depth))]
        token = _pick(rng, config.weights, choices)
        if token == "x":
            return token
        if token == "literal":
            return number(config.literal_range, path, "literal")
        need_child = required and token not in editable
        if token in SHIFTS:
            other = "shr" if token == "shl" else "shl"
            if "shift_direction" in config.edits and other in config.weights:
                changes.append((path + (0,), other))
            return [token, grow(depth - 1, path + (1,), need_child),
                    number(config.shift_range, path + (2,), "shift_amount")]
        if token in BINARY_OPS and token in editable:
            changes.extend((path + (0,), p) for p in BINARY_OPS if p != token and p in config.weights)
        side = rng.choice((1, 2)) if need_child else None
        return [token, grow(depth - 1, path + (1,), side == 1),
                grow(depth - 1, path + (2,), side == 2)]

    expr = grow(config.max_depth, (), True)
    path, value = _stream("edit", config.edit_seed, index).choice(changes)
    return Rule(f"Parent {index}", expr), Rule(f"Child {index}", _replace(expr, path, value))
