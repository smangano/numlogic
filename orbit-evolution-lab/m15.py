"""M15 experiment controller. Each presentation starts in a new process."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time

from oel import m15proof
from oel.m15trial import METHODS, Trial, cpu, digest

LAB = Path(__file__).resolve().parent
LOCK = LAB / "protocol/m15.json"
DEFAULT = LAB / "examples/m15/procedures/report.json"
FILES = ["m15.py", "oel/m15trial.py", "oel/m15program.py", "oel/m15proof.py",
         "oel/m15check.py", "../lean/M15Removal.lean", "../lean/M15Price.lean",
         "../lean/SmallMachine13814Frame.lean", "../lean-toolchain"]


def hashes():
    return {f: hashlib.sha256((LAB/f).read_bytes()).hexdigest() for f in FILES}


def protocol():
    p = json.loads(LOCK.read_text())
    if p["files"] != hashes() or p["methods"] != list(METHODS) or p["seeds"] != list(range(8)):
        raise ValueError("implementation changed since freeze")
    return p


def dump(path, obj):
    with path.open("x") as f:
        json.dump(obj, f, sort_keys=True, separators=(",", ":"))
        f.write("\n")


def worker(folder, mode, method, seed, limit=None):
    p = protocol()
    root = folder / f"{mode}-{method}-{seed}"
    mask = None
    if mode == "delete":
        primary = folder / f"main-{method}-{seed}.json"
        mask = tuple(json.loads(primary.read_text())["certificate"]["reader"])
    start = time.monotonic()
    resource.setrlimit(resource.RLIMIT_CPU, (118, 119))
    trial = Trial(method, seed, mask=mask)
    with gzip.open(root.with_suffix(".gz"), "xb", compresslevel=1) as f:
        result = trial.run(limit or p["max_attempts"], p["search_stop_cpu"], f)
    result["mask"] = mask
    result["cpu"] = round(cpu(), 6)
    result["child_cpu"] = round(cpu()-time.process_time(), 6)
    result["wall"] = round(time.monotonic()-start, 6)
    if result["cpu"] >= p["slot_seconds"]:
        raise RuntimeError("slot overrun")
    dump(root.with_suffix(".json"), result)


def launch(job):
    folder, mode, method, seed = job
    command = [sys.executable, "-I", "-B", "-c",
               "import sys;sys.path.insert(0,sys.argv.pop(1));"
               "from m15 import worker;from pathlib import Path;"
               "worker(Path(sys.argv[1]),sys.argv[2],sys.argv[3],int(sys.argv[4]))",
               str(LAB), str(folder), mode, method, str(seed)]
    subprocess.run(command, timeout=600, check=True, cwd=LAB)
    r = json.loads((folder / f"{mode}-{method}-{seed}.json").read_text())
    print(mode, method, seed, r["status"], r["attempts"], r["cpu"], flush=True)
    return r


def report(folder, jobs):
    p = protocol()
    folder.mkdir(exist_ok=False, parents=True)
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        runs = list(pool.map(launch, [(folder, "main", m, s)
                                     for s in p["seeds"] for m in p["methods"]]))
        audits = list(pool.map(launch, [(folder, "delete", r["method"], r["seed"])
                                      for r in runs if r["method"] == "evolution" and r["success"]]))
    summary = dict(format="oel.m15.v3", methods=list(METHODS), budget=p["total_seconds"],
                   protocol=digest(p), python=sys.version, platform=platform.platform(),
                   elapsed=round(time.monotonic()-start, 6), runs=runs, audits=audits)
    validate(summary)
    dump(folder/"report.json", summary)
    print("Report saved to", folder/"report.json")


def validate(report, replay=False):
    p = protocol()
    if (report["protocol"] != digest(p) or report["format"] != "oel.m15.v3" or
            report["budget"] != p["total_seconds"] or report["methods"] != list(METHODS)):
        raise ValueError("wrong protocol or budget")
    if any(r["mask"] is not None for r in report["runs"]):
        raise ValueError("primary slot masked")
    slots = {(r["method"], r["seed"]) for r in report["runs"]}
    if slots != {(m,s) for m in METHODS for s in range(8)} or len(report["runs"]) != 32:
        raise ValueError("wrong or duplicate slots")
    to_mask = {r["seed"]: r["certificate"]["reader"] for r in report["runs"]
               if r["method"] == "evolution" and r["success"]}
    if (len(report["audits"]) != len(to_mask) or
            {r["seed"]: r["mask"] for r in report["audits"]} != to_mask or
            any(r["method"] != "evolution" for r in report["audits"])):
        raise ValueError("wrong audit slots")
    for s in range(8):
        if len({r["probes"] for r in report["runs"] if r["seed"] == s}) != 1:
            raise ValueError("unmatched O streams")
    total = 0
    proofs = {}
    for r in report["runs"] + report["audits"]:
        if not 0 < r["cpu"] <= p["slot_seconds"] or r["attempts"] != sum(r["counts"].values()):
            raise ValueError("accounting failure")
        total += r["cpu"]
        for idx, obj in enumerate(r["records"], 1):
            if obj["id"] != idx or any(not 0 < j < idx for j in obj["parents"]):
                raise ValueError("broken proof history")
        cert = r["certificate"]
        if (bool(cert) != r["success"] or r["success"] != (r["status"] == "proved") or
                any(obj["verdict"] == "proved" for obj in r["records"]) != r["success"]):
            raise ValueError("success without certificate")
        if cert:
            prices = cert["prices"]
            if not m15proof.accepts(prices):
                raise ValueError("invalid signed certificate")
            if replay and digest(prices) not in proofs:
                proofs[digest(prices)] = m15proof.kernel(prices)
            if replay and cert["proof"] != proofs[digest(prices)]:
                raise ValueError("kernel replay disagrees")
    if total > p["total_seconds"]:
        raise ValueError("budget exhausted")
    print(f"{len(slots)} slots, {len(report['audits'])} deletion runs, {total:.3f} CPU seconds")
    if replay:
        print("Distinct price tables checked in Lean:", len(proofs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--run", type=Path, metavar="NEW_DIR")
    mode.add_argument("--validate", type=Path, nargs="?", const=DEFAULT)
    mode.add_argument("--source", nargs=2, metavar=("METHOD","SEED"))
    parser.add_argument("--jobs", type=int, default=8, choices=range(1,33))
    args = parser.parse_args()
    if args.run:
        report(args.run.resolve(), args.jobs)
    elif args.validate:
        validate(json.loads(args.validate.read_text()), replay=True)
    else:
        method, seed = args.source
        run = next(r for r in json.loads(DEFAULT.read_text())["runs"]
                   if r["method"] == method and r["seed"] == int(seed))
        if not run["success"]:
            parser.error("this presentation did not close the goal")
        print(m15proof.source(run["certificate"]["prices"]))


if __name__ == "__main__":
    main()
