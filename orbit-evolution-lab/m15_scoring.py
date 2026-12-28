"""Two M15 ablations. Import the frozen search and verifier without modifying them."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import gzip
import hashlib
import json
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time

import m15
from oel.m15program import schedule
from oel.m15trial import Trial, cpu, digest

VARIANTS = ("prefix_eager", "prefix_lazy")
METHODS = ("fresh_random", "evolution", *VARIANTS)
SPEC = m15.LAB / "milestones/M15-scoring-protocol.md"


def fingerprint():
    return digest([m15.protocol(), SPEC.read_text(), Path(__file__).read_text()])


def run_trial(trial, limit, stop, tape):
    lazy = trial.method == "prefix_lazy"
    gen = schedule("evolution", trial.seed, trial.pruned)
    pending = {}
    scores, outcomes = Counter(), Counter()
    birth = None
    feedback = None
    status = "proposal cap"

    def log(event):
        line = repr(event).encode() + b"\n"
        tape.write(line)
        trial.trace.update(line)

    while trial.at < limit:
        if cpu() >= stop:
            status = "CPU reserve"
            break
        plan, parents = gen.send(feedback)
        trial.at += 1
        if lazy:
            # No rule has this source. The frozen prefix, including alias and
            # mask handling, runs to completion without sampling a graph.
            feedback, _, _ = trial.attempt(replace(plan, source="prefix_only"))
            if feedback:
                pending[trial.at] = plan
        else:
            before = trial.tables
            raw = trial.attempt(plan)
            if raw[0] <= 3:
                feedback = raw[0]
            else:
                # Reconstruct the level BEFORE either empirical promotion.
                reader = plan.reader
                if reader[0] == "use":
                    reader = trial.history[reader[1]][0]
                feedback = 1 + len(trial.growth[reader][1])
        if not 0 <= feedback <= 3:
            raise ValueError("invalid prefix score")
        scores[feedback] += 1
        log(("P", trial.at, plan.parts(), parents, feedback))
        for serial in (parents if lazy else (trial.at,)):
            if lazy:
                selected = pending.pop(serial, None)
                if selected is None:
                    continue
                before = trial.tables
                raw = trial.attempt(selected)
                # Count a successful helper lookup only at admission.
                if selected.reader[0] == "use":
                    trial.pcalls[selected.reader[1]] -= 1
            level, outcome, data = raw
            outcomes[outcome] += 1
            log(("T", serial, level, outcome, data, trial.tables-before))
            if trial.evidence:
                birth = serial
                break
        pending.pop(trial.at-64, None)
        if trial.evidence:
            status = "proved"
            break
    return dict(method=trial.method, seed=trial.seed, attempts=trial.at, status=status,
                success=trial.evidence is not None, records=trial.records, scores=dict(scores),
                counts=dict(outcomes), tables=trial.tables, calls=dict(trial.pcalls),
                distinct=len(trial.seen), trace=trial.trace.hexdigest(),
                probes=digest(trial.system.ticks), certificate=trial.evidence, birth=birth)


def worker(folder, mode, method, seed):
    p = m15.protocol()
    if method not in VARIANTS or mode not in ("main", "delete") or seed not in p["seeds"]:
        raise ValueError("unknown treatment")
    mask = None
    if mode == "delete":
        main = json.loads((folder/f"main-{method}-{seed}.json").read_text())
        mask = tuple(main["certificate"]["reader"])
    root = folder / f"{mode}-{method}-{seed}"
    start = time.monotonic()
    resource.setrlimit(resource.RLIMIT_CPU, (118, 119))
    trial = Trial(method, seed, mask=mask)
    with gzip.open(root.with_suffix(".gz"), "xb", compresslevel=1) as tape:
        result = run_trial(trial, p["max_attempts"], p["search_stop_cpu"], tape)
    result.update(mask=mask, cpu=round(cpu(), 6),
                  child_cpu=round(cpu()-time.process_time(), 6),
                  wall=round(time.monotonic()-start, 6))
    if result["cpu"] >= p["slot_seconds"]:
        raise RuntimeError("slot overrun")
    m15.dump(root.with_suffix(".json"), result)


def launch(job):
    folder, mode, method, seed = job
    if method not in VARIANTS:
        return m15.launch(job)
    command = [sys.executable, "-I", "-B", "-c",
               "import sys;sys.path.insert(0,sys.argv.pop(1));"
               "from m15_scoring import worker;from pathlib import Path;"
               "worker(Path(sys.argv[1]),sys.argv[2],sys.argv[3],int(sys.argv[4]))",
               str(m15.LAB), str(folder), mode, method, str(seed)]
    subprocess.run(command, timeout=600, check=True, cwd=m15.LAB)
    r = json.loads((folder / f"{mode}-{method}-{seed}.json").read_text())
    print(mode, method, seed, r["status"], r["attempts"], r["cpu"], flush=True)
    return r


def run(folder, jobs):
    p = m15.protocol()
    frozen = fingerprint()
    folder.mkdir(exist_ok=False, parents=True)
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        runs = list(pool.map(launch, [(folder, "main", m, s)
                                     for s in p["seeds"] for m in METHODS]))
        audits = list(pool.map(launch, [(folder, "delete", r["method"], r["seed"])
                                      for r in runs if r["method"] != "fresh_random"
                                      and r["success"]]))
    if frozen != fingerprint():
        raise ValueError("experiment implementation changed during run")
    m15.dump(folder/"report.json", dict(protocol=frozen, python=sys.version,
             platform=platform.platform(), workers=jobs,
             elapsed=round(time.monotonic()-start, 6), runs=runs, audits=audits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new directory for full logs")
    parser.add_argument("--jobs", type=int, default=24, choices=range(1,25))
    args = parser.parse_args()
    run(args.out.resolve(), args.jobs)
