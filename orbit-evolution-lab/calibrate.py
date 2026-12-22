"""Public calibration only. Never pass example metadata into the search process."""

import argparse
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import platform
import subprocess
import sys
from time import monotonic

from protocol.freeze import verify
from oel import counts, weighted_kernel
from oel._worker import command
from oel.generate import canonical, proposal, replace
from oel.interpreter import evaluate, measure
from oel.language import RULES, PROTOCOL, describe, derive
from oel.record import cpu, save
from oel.scanner import table
from oel.shapes import history, num, pairwise, translate
from oel.engine import evaluate_proposal
from run_controls import ROOT, scan, trials

PLAN = json.loads((PROTOCOL / "calibration.json").read_text())
PHASES = ("generation_ms", "sample_ms", "production_ms", "checking_ms", "library_ms")


def environment():
    return {"os": platform.system(), "version": platform.release(), "machine": platform.machine(),
            "python": platform.python_version(), "protocol": verify()}


def references():
    """Private evaluator fixtures. The worker has no imports of this module."""
    for _, code, claim, status, _ in trials():
        if status != "verified" or code not in (321, 25902, 17169, 17262):
            continue
        a = claim["args"]
        timing = [num(a["delay"]), num(a.get("gap", a.get("period")))]
        if claim["method"] == "counter":
            stmt = ["split", pairwise(0, "add", 1, "max"), *timing, num(a["floor"])]
        elif claim["method"] == "weighted":
            stmt = ["bound", history(a["weights"], a["first"], a["last"]), *timing, num(a["extra"])]
        else:
            stmt = ["return", ["num", ["map", ["flip", ["bit"]]]], *timing]
        yield code, claim, ["main", stmt]


def _independent_score(args, x):
    if "floor" in args:
        return max(map(len, bin(x)[2:].split("1"))) if x else 0
    if "rank" in args:
        return (1 << x.bit_length()) - 1 - x
    from oel.weighted import score
    return score(args, x)


def certify(out):
    start = cpu()
    examples = list(references())
    totals = counts.counts(RULES, max(describe(t)[0] for _, _, t in examples))
    save(out / "counts.json", {k: list(map(str, v)) for k, v in totals.items()})
    reports = []
    for code, candidate, tree in examples:
        begin = cpu()
        cost, steps = describe(tree)
        heads = [list(head) for _, _, head, _ in steps]
        if derive(heads) != tree or translate(tree, candidate["rows"]) != candidate:
            raise RuntimeError("unreachable or incorrectly translated reference")
        rows = table(candidate["rows"])
        fn = measure(tree, rows)
        for x in [*range(256), 1 << 512, (1 << 513)-57]:
            if fn(x) != _independent_score(candidate["args"], x):
                raise RuntimeError(f"measurement disagreement on input {x}")
        item = proposal(tree)
        evaluate_proposal(rows, item, PLAN["probes"], begin + PLAN["reference_seconds"])
        elapsed = cpu() - begin
        save(out / f"reference-{code}.json", item)
        if item["verdict"] != "verified" or elapsed > PLAN["reference_seconds"]:
            raise RuntimeError(f"pause: reference {code} failed its isolation control")
        reports.append(dict(machine=str(code), type="claim", tree=tree, derivation=heads, cost=cost,
                            count=str(sum(totals["claim"][:cost+1])), cpu_ms=round(elapsed*1000),
                            checker=item["checker"], verdict=item["verdict"]))
        print("reference", code, cost, item["verdict"], round(elapsed, 3), flush=True)
    demo = demonstrate(examples[0][2])
    save(out / "references.json", dict(environment=environment(), references=reports, demo=demo,
                                       total_ms=round((cpu()-start)*1000)))


def demonstrate(after):
    # Both the mutation location and the suggested change are public fixtures.
    path = [1, 1, 2, 1, 2]
    before = replace(after, path, ["b", 1])
    if replace(before, path, ["b", 0]) != after:
        raise RuntimeError("demo mutation no longer matches the claim")
    rows = table(scan.transitions(321))

    def program(tree):
        trace = evaluate(tree, rows, 86, trace=True)["trace"]
        item = proposal(tree)
        evaluate_proposal(rows, item, [86])
        return dict(tree=canonical(tree), type="claim", cost=item["cost"],
                    verdict=item["verdict"], trace=trace)

    demo = dict(machine="321", seed="86", edit="Change the tested bit from 1 to 0.",
                before=program(before), after=program(after))
    if (demo["before"]["verdict"], demo["after"]["verdict"]) != ("refuted", "verified"):
        raise RuntimeError("unexpected demonstration verdict")
    return demo


def summarize(result):
    attempts = result["attempts"]
    cost = defaultdict(Counter)
    for a in attempts:
        key = str(a.get("cost", a.get("kind", "timeout")))
        cost[key][a["verdict"]] += 1
    return dict(verdict=result["verdict"], cpu_ms=round(result["cpu_ms"], 3),
                overrun_ms=round(result["overrun_ms"], 3),
                phases={k: round(sum(a[k] for a in attempts), 3) for k in PHASES},
                attempted=len(attempts), completed=sum(a["verdict"] != "timeout" for a in attempts),
                probe_failures=sum("probe_audit" in a for a in attempts),
                probe_audits=sum(a.get("probe_audit", False) for a in attempts),
                outcomes=dict(Counter(a["verdict"] for a in attempts)), by_cost=cost)


def controls(out):
    start, wall = cpu(), monotonic()
    slots = []
    for index, code in enumerate(PLAN["controls"]):
        for method in PLAN["methods"]:
            request = dict(data=scan.transitions(code), method=method, seconds=PLAN["slot_seconds"],
                           seed=PLAN["seed"] + index, probes=PLAN["probes"], audit=PLAN["audit"])
            worker = subprocess.run(command("slot"), cwd=ROOT, text=True,
                                    pass_fds=weighted_kernel.pass_fds(),
                                    input=canonical(request), capture_output=True, timeout=480, check=False)
            if worker.returncode:
                raise RuntimeError(f"{method} worker failed: {worker.stderr[:2048]}")
            result = json.loads(worker.stdout)
            with gzip.open(out / f"{code}-{method}.json.gz", "wt", encoding="utf-8") as f:
                json.dump(dict(request=request, result=result), f, separators=(",", ":"))
            summary = summarize(result)
            slots.append(dict(machine=str(code), method=method, **summary))
            print(code, method, summary["verdict"], summary["attempted"], summary["cpu_ms"], flush=True)
    save(out / "slots.json", dict(environment=environment(), slots=slots, total_ms=round((cpu()-start)*1000),
                                  wall_ms=round((monotonic()-wall)*1000)))


def snapshot(out):
    refs, runs = [json.loads((out / (key+".json")).read_text()) for key in ("references", "slots")]
    if refs["environment"] != runs["environment"] or refs["environment"]["protocol"] != verify():
        raise RuntimeError("incompatible measurements")
    methods = []
    for method in PLAN["methods"]:
        selected = [s for s in runs["slots"] if s["method"] == method]
        methods.append(dict(name=method, tried=sum(s["attempted"] for s in selected),
                            checked=sum(s["completed"] for s in selected),
                            solved=sum(s["verdict"] == "verified" for s in selected),
                            slots=len(selected), cpu_ms=round(sum(s["cpu_ms"] for s in selected))))
    if (len(refs["references"]) != 4 or any(r["verdict"] != "verified" for r in refs["references"])
            or any(m["slots"] != len(PLAN["controls"]) for m in methods)):
        raise RuntimeError("missing calibration data")
    outcomes = Counter(s["verdict"] for s in runs["slots"] if s["method"] in ("Reset", "Inherit"))
    passed = outcomes["verified"] > 0 and outcomes["timeout"] > 0
    reason = ("All references checked. The two evolutionary methods recorded both successes and CPU-limited misses."
              if passed else "The evolutionary controls did not show both a checked solution and a CPU-limited miss.")
    public = [{k: r[k] for k in ("machine", "cost", "count", "type")} for r in refs["references"]]
    save(out / "calibration.json", dict(format="oel.calibration.v1", decision="go" if passed else "pause",
                                        reason=reason, demo=refs["demo"], references=public, methods=methods))
    print(reason)


def bundle(out):
    """Keep compact packets and every attempted tree alongside the summaries."""
    folder = out / "m12"
    folder.mkdir()
    for file in out.glob("reference-*.json"):
        data = canonical(json.loads(file.read_text())).encode()
        (folder / (file.name + ".gz")).write_bytes(gzip.compress(data, mtime=0))
    for file in out.glob("*.json.gz"):
        file.rename(folder / file.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    verify()
    args.out.mkdir(parents=True, exist_ok=False)
    begin = cpu()
    with weighted_kernel.prebuild() as setup:
        setup["cpu_ms"] = round((cpu()-begin)*1000, 3)
        save(args.out / "setup.json", setup)
        certify(args.out)
        controls(args.out)
    snapshot(args.out)
    bundle(args.out)


if __name__ == "__main__":
    main()
