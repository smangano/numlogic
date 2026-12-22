"""Public M11 calibration. Only the two CLI subprocesses handle submissions."""

import argparse
import json
from pathlib import Path
import sys

from oel.driver import CLAIM
from oel.record import cpu, record, save

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "orbit-lab"))
from orbitlab import scan


def claim(code, method, **args):
    return {"format": CLAIM, "rows": scan.transitions(code), "method": method, "args": args}


def weighted(code, weights, gap, delay=0, first=(), last=()):
    return claim(code, "weighted", weights=weights, gap=gap, delay=delay, extra=0,
                 first=list(first), last=list(last))


def trials():
    # Public reference measurements only. All proof tables start empty.
    for code, floor, period, seed in [(321, 1, 2, 86), (25902, 0, 1, 511)]:
        for delay, suffix in [(1, "counter"), (0, "broken")]:
            proposal = claim(code, "counter", mark=[1, 0], floor=floor, delay=delay, period=period)
            yield f"{code}-{suffix}", code, proposal, "verified" if delay else "refuted", None if delay else seed
    for delay, suffix in [(2, "weighted"), (0, "broken")]:
        proposal = weighted(17169, [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 6, 5, 5], 2, delay,
                            [4, 4, 2, 0, 4, 4, 4, 4, 4, 4, 0, 0, 1, 3, 1, 3],
                            [3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 3])
        yield f"17169-{suffix}", 17169, proposal, "verified" if delay else "refuted", None if delay else 200
    mask = [[0, 1], [0, 0]]
    identity = [[0, 0], [0, 1]]
    proposal = claim(17262, "binary", rank=mask, delay=0, period=2)
    yield "17262-binary", 17262, proposal, "verified", None
    yield "17262-broken", 17262, claim(17262, "binary", rank=mask, delay=0, period=1), "refuted", 5
    yield "17262-damaged", 17262, proposal, "invalid", None
    yield "7998-halving", 7998, claim(7998, "binary", rank=identity, delay=0, period=1), "verified", None
    for code in (20918, 29127):
        yield f"{code}-escape", code, claim(code, "binary", rank=identity, delay=0, period=1), "refuted", 0
    yield "2457-weighted", 2457, weighted(2457, [2, 1], 1), "verified", None
    yield "1710-weighted", 1710, weighted(1710, [3, 1, 3, 1], 2), "verified", None
    yield "17169-constant", 17169, weighted(17169, [0], 2), "invalid", None
    projection = claim(13173, "projection", target=scan.transitions(17262))
    yield "13173-pending", 13173, projection, "conditional", None
    yield "13173-complete", 13173, projection, "verified", None


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    cases = []
    for name, code, candidate, expected, seed in trials():
        supplied, deps = None, []
        if name == "17262-damaged":
            supplied = json.loads((out / "17262-binary/evidence.json").read_text())
            supplied["body"]["edges"][0][0] = 0
        if name == "13173-complete":
            deps.append(json.loads((out / "17262-binary/evidence.json").read_text()))
        report = record(out / name, candidate, probes=[] if seed is None else [seed],
                        supplied=supplied, dependencies=deps)
        result = report["result"]
        production, checking = report["production_ms"], report["checking_ms"]
        case = dict(result, id=name, machine=str(code), method=candidate["method"],
                    production_ms=production, checking_ms=checking)
        cases.append(case)
        save(out / "review.json", {"format": "oel.review.v1", "cases": cases})
        print(name, result["verdict"], production, checking, result["detail"], flush=True)
        if result["verdict"] != expected or (expected == "refuted" and result["trace"][0] != str(seed)):
            raise RuntimeError(f"{name} failed its control. Stop before proceeding.")
    # Isolate the archived M10 timing control. Its helpers are never imported
    # by the M11 producer or referee. It is outside the review schema.
    from orbitlab import proof_search
    start = cpu()
    try:
        replay = proof_search.prepare(out)
        result = proof_search.control(2574, out, 120)
    finally:
        proof_search.close()
    elapsed = round(1000 * (cpu() - start))
    save(out / "m10.json", dict(environment=replay, result=result, total_ms=elapsed))
    print("2574 corrected width", result["status"], elapsed, flush=True)
    if result["status"] != "checked":
        raise RuntimeError("M10 corrected-width baseline failed")


def without_timing(path):
    snapshot = json.loads(path.read_text(encoding="utf-8"))
    for case in snapshot["cases"]:
        del case["production_ms"], case["checking_ms"]
    return snapshot


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new directory for submitted data and verdicts")
    parser.add_argument("--compare", type=Path, help="compare all saved fields except CPU timings")
    args = parser.parse_args()
    run(args.out.resolve())
    if args.compare and without_timing(args.out / "review.json") != without_timing(args.compare):
        raise SystemExit("Calibration disagrees with the supplied snapshot.")
