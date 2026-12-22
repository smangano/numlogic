"""M12 background rates on frozen random M10 development tables only."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import platform
from random import Random
import sys
from time import monotonic

from oel import counter, fixed, products
from oel.driver import CLAIM
from oel.record import ROOT, cpu, record, save
from oel.scanner import table
from protocol.freeze import verify

sys.path.insert(0, str(ROOT.parent / "orbit-lab"))
from orbitlab import proof_data, scan


PRODUCERS = ("binary", "counter", "weighted")


def digest(data):
    return sha256(json.dumps(data, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def population(plan):
    """Freeze the population before measuring any outcomes, including width."""
    dev = {item["code"]: item["family"] for item in proof_data.population()
           if item["split"] == "development"}
    excluded = {dev[code] for code in plan["controls"]}
    eligible = sorted(code for code, family in dev.items() if family not in excluded)
    settings = plan["baseline"]
    sample = Random(settings["seed"]).sample(eligible, settings["tables"])
    return dict(development=len(dev), excluded_groups=sorted(excluded),
                eligible=len(eligible), eligible_sha256=digest(eligible), sample=sample,
                sample_sha256=digest(sample), families=[dev[code] for code in sample])


def width_pass(rows):
    """M10 width criterion using the M12 finite certificates and no archive."""
    for kind, args in fixed.schedule():
        if kind != "width":
            return False
        verdict, proof = fixed._produce(rows, kind, args)
        attempt = dict(kind=kind, args=args, evidence=proof)
        if verdict == "proof":
            fixed._fresh(rows, attempt)
            return True
        if verdict != "refuted":
            raise RuntimeError("unresolved width split")
        fixed._check_miss(rows, attempt, verdict)
    raise RuntimeError("incomplete width schedule")


def intermediate(rows, args):
    """Audit the two counter obligations separately after a full miss."""
    evidence = {}
    bounds = counter._infer(rows, args["mark"], args["floor"])
    try:
        counter._verify(rows, args["mark"], args["floor"], bounds)
    except ValueError:
        pass
    else:
        evidence["contraction"] = bounds
    try:
        terminal = products.terminal(rows, **args)
    except products.Counterexample:
        pass
    else:
        products.check_terminal(rows, evidence=terminal, **args)
        evidence["terminal"] = terminal
    if len(evidence) == 2:
        raise RuntimeError("both obligations passed after a full miss")
    return evidence


def slot(out, rows, producer, settings, probes):
    """One clock covers all parameters, probes, record writes and checking."""
    start = cpu()
    deadline = start + settings["seconds"]
    attempts = []
    status = "refuted"
    for index, args in enumerate(settings[producer]):
        if cpu() >= deadline:
            break
        candidate = dict(format=CLAIM, rows=list(map(list, rows)), method=producer, args=args)
        folder = out / str(index)
        rec = record(folder, candidate, probes=probes)
        result = rec["result"]
        verdict = result["verdict"]
        if verdict not in ("verified", "refuted", "unsupported"):
            raise RuntimeError(f"unexpected referee verdict: {result}")
        attempt = dict(index=index, verdict=verdict, checker=result["checker"],
                       production_ms=rec["production_ms"], checking_ms=rec["checking_ms"],
                       evidence_sha256=digest(json.loads((folder / "evidence.json").read_bytes())))
        attempts.append(attempt)
        if verdict == "verified":
            status = "verified"
            break
        if verdict == "unsupported":
            status = "unsupported"
        if producer == "counter" and cpu() < deadline:
            partial = intermediate(rows, args)
            if partial:
                save(folder / "partial.json", partial)
                attempt["partial"] = list(partial)
    elapsed = cpu() - start
    if elapsed >= settings["seconds"]:
        status = "timeout"
    # No credit for partial checks in a late or ultimately successful slot.
    partial = sorted({name for a in attempts for name in a.get("partial", [])}
                     if status in ("refuted", "unsupported") else set())
    return dict(status=status, partial=partial, attempts=attempts, cpu_ms=round(1000 * elapsed, 3),
                overrun_ms=round(1000 * max(0, elapsed - settings["seconds"]), 3))


def summarize(records):
    by_group = {}
    for name, width in (("all", None), ("width_pass", True), ("width_fail", False)):
        totals = {}
        for method in PRODUCERS:
            slots = [row[method] for row in records if width is None or row["width"] == width]
            counts = {outcome: sum(s["status"] == outcome for s in slots)
                      for outcome in ("verified", "refuted", "unsupported", "timeout")}
            totals[method] = dict(tables=len(slots), **counts,
                                  partial=sum(bool(s["partial"]) for s in slots),
                                  contraction=sum("contraction" in s["partial"] for s in slots),
                                  terminal=sum("terminal" in s["partial"] for s in slots),
                                  cpu_ms=round(sum(s["cpu_ms"] for s in slots), 3))
        by_group[name] = totals
    return by_group


def run(out):
    wall, start = monotonic(), cpu()
    hashes = verify()
    plan = json.loads((ROOT / "protocol/calibration.json").read_bytes())
    settings = plan["baseline"]
    sample = population(plan)
    out.mkdir(parents=True, exist_ok=False)
    save(out / "sample.json", sample)
    records = []
    print("M12 development sample", sample["sample"], flush=True)
    for index, code in enumerate(sample["sample"]):
        rows = table(scan.transitions(code))
        item = dict(code=code, width=width_pass(rows))
        for method in PRODUCERS:
            folder = out / str(index) / method
            item[method] = slot(folder, rows, method, settings, plan["probes"])
        print(code, item["width"], *(item[m]["status"] for m in PRODUCERS), flush=True)
        records.append(item)
    if verify() != hashes:
        raise RuntimeError("protocol changed during calibration")
    summary = summarize(records)
    total = 1000 * (cpu() - start)
    report = dict(format="oel.background.v1", hashes=hashes, population=sample,
                  python=platform.python_version(), system=platform.system(), machine=platform.machine(),
                  seconds=settings["seconds"], records=records, summary=summary,
                  cpu_ms=round(total, 3), wall_ms=round(1000 * (monotonic() - wall), 3))
    save(out / "background.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="fresh directory for records and proofs")
    print(json.dumps(run(parser.parse_args().out)["summary"], indent=2))
