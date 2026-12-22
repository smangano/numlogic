"""Audit the saved M12 calibration. Never use recorded verdicts as proofs."""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory

import calibrate
from oel import counts, fixed
from oel.engine import isolated
from oel.generate import Search, identity, normalize
from oel.language import RULES, derive, describe
from oel.record import cpu, save
from oel.scanner import table
from oel.shapes import translate
from protocol.freeze import verify


def require(test, message):
    if not test:
        raise ValueError(message)


def read(folder, name):
    with gzip.open(folder / "m12" / (name + ".json.gz"), "rt") as stream:
        return json.load(stream)


def audit(folder, *, proofs=False):
    """Validate derived artifacts everywhere, replay proofs on request."""
    expected = verify()
    references, run, report = [json.loads((folder / (name + ".json")).read_text())
                               for name in ("references", "slots", "calibration")]
    for data in (references, run):
        require(data["environment"]["protocol"] == expected, "wrong calibration protocol")
    plan = calibrate.PLAN
    cases = list(calibrate.references())
    require(len(references["references"]) == len(cases), "missing reference cases")
    totals = counts.counts(RULES, max(describe(tree)[0] for _, _, tree in cases))
    require(json.loads((folder / "counts.json").read_text()) ==
            {name: list(map(str, row)) for name, row in totals.items()}, "grammar counts differ")
    checks = Counter()
    for r, (code, claim, tree) in zip(references["references"], cases):
        cost = describe(tree)[0]
        require(r["tree"] == derive(r["derivation"]) == tree and r["machine"] == str(code)
                and r["cost"] == cost and int(r["count"]) == sum(totals["claim"][:cost+1])
                and r["cpu_ms"] <= 1000*plan["reference_seconds"], "reference mismatch")
        item = read(folder, f"reference-{code}")
        require(item["tree"] == tree and item["verdict"] == r["verdict"] == "verified"
                and item["packet"]["candidate"] == translate(tree, claim["rows"]) == claim,
                "incorrect reference binding")
        if proofs:
            require(isolated(claim["rows"], tree, item["packet"]) == item["result"],
                    "reference replay failed")
        checks["references"] += 1
    require(references["demo"] == calibrate.demonstrate(cases[0][2]), "edit trace changed")
    slots = []
    for index, code in enumerate(plan["controls"]):
        rows = calibrate.scan.transitions(code)
        reset = None
        for method in plan["methods"]:
            raw = read(folder, f"{code}-{method}")
            request, result = raw["request"], raw["result"]
            require(request == dict(data=rows, method=method, seconds=plan["slot_seconds"],
                                    seed=plan["seed"]+index, probes=plan["probes"]), "wrong slot")
            attempts = result["attempts"]
            if method != "Fixed":
                generator = Search(method, random.Random(request["seed"]))
                for a in attempts:
                    proposal = generator.draw()
                    require(all(a[key] == value for key, value in proposal.items()),
                            "edited program or lineage drifted")
                    if a["verdict"] != "timeout":
                        generator.feedback(a)
                    require(a["version"] == identity(a["tree"]) and a["normalized"] == normalize(a["tree"])
                            and describe(a["tree"])[0] == a["cost"], "proposal mismatch")
                if method in {"Directed", "Inherit"}:
                    require(generator.library == result["library"], "helper versions drifted")
                if method == "Reset":
                    reset = [a["tree"] for a in attempts]
                if method == "Inherit":
                    n = min(len(reset), len(attempts))
                    require(n and reset[:n] == [a["tree"] for a in attempts[:n]], "empty libraries diverged")
            for i, attempt in enumerate(attempts):
                on_time = attempt["verdict"] == "verified"
                late = attempt.get("result", {}).get("verdict") == "verified" and not on_time
                if not (on_time or late):
                    continue
                require(i == len(attempts)-1, "continued after accepted proof")
                if late:
                    require(attempt["verdict"] == "timeout", "wrong late classification")
                if proofs:
                    if method == "Fixed":
                        require(fixed._fresh(table(rows), attempt) == attempt["checker"], "fixed replay failed")
                    else:
                        outcome = isolated(rows, attempt["tree"], attempt["packet"])
                        require(outcome == attempt["result"] and outcome["verdict"] == "verified",
                                "typed replay failed")
                checks["late" if late else "in_time"] += 1
            require((result["verdict"] == "verified") ==
                    (attempts[-1]["verdict"] == "verified" and result["cpu_ms"] < 1000*request["seconds"]),
                    "incorrect slot credit")
            require(abs(result["overrun_ms"]-max(0, result["cpu_ms"]-1000*request["seconds"])) < 0.001,
                    "incorrect overrun")
            slots.append(dict(machine=str(code), method=method, **calibrate.summarize(result)))
    require(slots == run["slots"], "slot summary mismatch")
    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        save(out / "references.json", references)
        save(out / "slots.json", run)
        calibrate.snapshot(out)
        require(report == json.loads((out / "calibration.json").read_text()), "notebook snapshot mismatch")
    return checks


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", action="store_true", help="also check every positive, including overruns")
    parser.add_argument("--directory", type=Path, default=calibrate.ROOT / "examples")
    args = parser.parse_args()
    start = cpu()
    print(audit(args.directory, proofs=args.proofs))
    print(f"Audit used {cpu()-start:.3f} CPU seconds.")
