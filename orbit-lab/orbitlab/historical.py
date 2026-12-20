"""Replay one fixed development population against the three historical scripts."""

from collections import Counter
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from . import historical_reference
from .historical_evidence import CAP, HORIZON, evidence, follow_up, screen
from .historical_sample import DEADLINE, LARGE, SEED, SMALL, HistoricalSample
from .manifest import digest, runtime
from .pairs import _matches
from .reports import exact_json


QUICK = {"eligible": 128, "proposals": 781, "hits": 1, "threshold": 8, "feasible": False}
FULL = {"eligible": 20000, "proposals": 144383, "hits": 80, "flagged_hits": 59,
        "false_positives": 2, "missed_hits": 21, "persist_64": 16, "filtered": 9}
KINDS = {"delayed_descent": 2, "cycle": 5, "growth": 2}
# Both implementations use Python's random module. Detect shared changes
# to the stream even if the two versions and the historical totals agree.
FINGERPRINTS = {
    "quick": {"records": "ad3f07e5740102119da8f3aebaacc0338438286f7ba5af357fa30830a8e8e911",
              "probes": "5c2ac6b4d363489a828ed44e50d9e6adc5043c94c2a4917662b54e2a36ed12c8"},
    "full": {"records": "1543bb55ec525fff45b795bb58f093f987a21244b6c473325d64eb951477e97e",
             "probes": "5853f8bc44f9a440250726678b2d2f7a7b3ed90b002536563d0f913b30142683"},
}


@contextmanager
def _phase(times, name):
    start = perf_counter_ns()
    yield
    times[name] += perf_counter_ns() - start


def _reference(count, single):
    """Keep the reference scripts, including their own global RNG, out of the driver."""
    args = [sys.executable, "-B", "-I", str(Path(historical_reference.__file__).resolve())]
    if single:
        args.append("--pair")
    result = subprocess.run([*args, str(count)], capture_output=True)
    if result.returncode:
        raise ValueError("historical reference failed: " + result.stderr.decode(errors="replace").strip())
    return iter(result.stdout.splitlines())


def _next(records):
    line = next(records, None)
    if line is None:
        return None
    row = json.loads(line)
    # The published audit sorts the two source strings. Recover the actual edit
    # direction before comparing either the trees or the per-member results.
    if row.pop("parent_index", 0):
        for key in ("rules", "first", "probed"):
            row[key].reverse()
    return row


def _mismatch(manifest, stage, driver, reference, number=None):
    option = f"--pair {number}" if number is not None else f"--{manifest['mode']}"
    if number is None and manifest["check_all"]:
        option += " --check-all"
    return {"format": "orbit-lab.historical-mismatch.v1", "verified": False,
            "manifest": manifest, "stage": stage, "number": number,
            "driver": driver, "reference": reference, "replay": f"python3 -B -m orbitlab historical {option}"}


def _check_comparison(row, record):
    report = row["comparison"]
    if (report["hit"] is not (record["first"].count(None) == 1) or
            report["baseline"] != {"cutoff": SMALL, "parent": "pass", "child": "pass", "outcome": "both_pass"}):
        return False
    for side, expr, first in zip(("parent", "child"), record["rules"], record["first"]):
        result = report[side]
        seed = None if first is None else str(first)
        if (report["pair"][side]["expr"] != expr or result["tested"] != LARGE - 2 or
                result["unknown_count"] != 0 or result["status"] != ("pass" if first is None else "fail") or
                result["minimum_failure"] != seed or result["first_failure"] != seed):
            return False
    return True


def _totals(rows, number, proposal):
    hits = [r for r in rows if r["hit"]]
    missed = [r for r in hits if not r["flagged"]]
    persistent = [r for r in missed if r["persists_64"]]
    filtered = [r for r in persistent if not r["fixed"]]
    return dict(eligible=number, proposals=proposal, hits=len(hits),
                flagged_hits=len(hits) - len(missed), false_positives=len(rows) - len(hits),
                missed_hits=len(missed), persist_64=len(persistent), filtered=len(filtered))


def replay(mode, *, pair=None, records=None, check_all=False):
    """Return one portable summary, a single comparison, or the first discrepancy.

    If supplied, records is a binary file for all verified pairs in order.
    An individual replay still consumes every earlier generation draw but
    does no large sweeps for preceding pairs. check_all extends M03 verification
    to the whole population without changing the selection of portable rows.
    """
    if type(check_all) is not bool or (check_all and mode == "pair"):
        raise ValueError("--check-all requires --quick or --full")
    if mode == "pair":
        if type(pair) is not int or not 1 <= pair <= FULL["eligible"]:
            raise ValueError("historical pair must be between 1 and 20000")
        count = pair
    elif mode in ("quick", "full") and pair is None:
        count = QUICK["eligible"] if mode == "quick" else FULL["eligible"]
    else:
        raise ValueError("choose quick, full or a historical pair")
    start = perf_counter_ns()
    manifest = {"profile": "feedback-1219", "mode": mode, "seed": SEED, "eligible_target": count,
                "small_cutoff": SMALL, "cutoff": LARGE, "deadline": DEADLINE, "second_deadline": 64,
                "long_deadline": 1000, "followup_horizon": HORIZON, "followup_max_bits": CAP,
                "development_only": True, "check_all": check_all,
                "reference_sha256": historical_reference.PINS, **runtime()}
    times = Counter()
    with _phase(times, "reference"):
        reference = _reference(count, pair is not None)
    sample = HistoricalSample()
    pairs = sample.pairs(count)
    rows = []
    comparisons_checked = 0
    stream = hashlib.sha256()
    for index in range(1, count + 1):
        with _phase(times, "sampling"):
            number, attempt, a, b = next(pairs)
        if pair is not None and index != pair:
            continue
        with _phase(times, "screen"):
            actual, revisit = screen(number, attempt, a, b)
        history = None
        if revisit:
            with _phase(times, "followup"):
                actual["fates"], history = follow_up(number, *revisit)
                actual["passes_1000"] = history["passes_1000"]
        with _phase(times, "verification"):
            expected = _next(reference)
            if not _matches(actual, expected):
                return _mismatch(manifest, "pair", actual, expected, index)

        save = actual["first"].count(None) == 1 or len(set(actual["probed"])) == 2
        if pair is not None or check_all or save:
            with _phase(times, "comparison"):
                row = evidence(actual, history)
                if not _check_comparison(row, expected):
                    return _mismatch(manifest, "comparison", row, expected, index)
                comparisons_checked += 1
                if save:
                    rows.append(row)
        with _phase(times, "verification"):
            encoded = (exact_json(actual, compact=True, sort_keys=True) + "\n").encode("ascii")
            stream.update(encoded)
            if records is not None:
                records.write(encoded)
        if pair is not None:
            if _next(reference) is not None:
                raise ValueError("unexpected data after historical pair")
            return {"format": "orbit-lab.historical-pair.v1", "manifest": manifest,
                    "verified": True, "driver": actual, "reference": expected, "row": row}
        if index == QUICK["eligible"]:
            hits = sum(row["hit"] for row in rows)
            threshold = QUICK["threshold"]
            quick = dict(eligible=index, proposals=attempt, hits=hits, threshold=threshold,
                         feasible=attempt <= 4096 and min(hits, index - hits) >= threshold)
            if not _matches(quick, QUICK):
                return _mismatch(manifest, "feasibility", quick, QUICK)

    probes = sample.probes()
    original = _next(reference)
    if not _matches(probes, original) or _next(reference) is not None:
        return _mismatch(manifest, "probe draws", probes, original)
    fingerprints = {"records": stream.hexdigest(), "probes": digest(probes)}
    if fingerprints != FINGERPRINTS[mode]:
        return _mismatch(manifest, "stream fingerprints", fingerprints, FINGERPRINTS[mode])
    counts = _totals(rows, number, attempt)
    kinds = dict(Counter(row["followup"]["kind"] for row in rows if row["followup"]))
    if mode == "full":
        if not _matches(counts, FULL):
            return _mismatch(manifest, "totals", counts, FULL)
        if not _matches(kinds, KINDS):
            return _mismatch(manifest, "follow-up", kinds, KINDS)
    times["total"] = perf_counter_ns() - start
    return {"format": "orbit-lab.historical.v1", "verified": True, "manifest": manifest,
            "quick": quick, "counts": counts, "comparisons_checked": comparisons_checked,
            "rejections": dict(sample.rejections),
            "followup_counts": kinds, "probes": probes, "records_sha256": stream.hexdigest(),
            "phase_ms": {k: round(v / 1e6) for k, v in times.items()}, "rows": rows}
