"""Replay complete M13 logs without access to a prebuilt proof cache."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from time import monotonic, sleep

import discovery as run
from discovery_replay import check_slot
from oel.record import cpu


def audit_worker(out, key, sha):
    start = cpu()
    if run.digest(out / (key + ".json.gz")) != sha:
        raise ValueError("log digest mismatch")
    item = run.load_raw(out, key)
    counts = check_slot(item["request"], item["result"])
    return dict(counts, sha256=sha, audit_ms=round(1000*(cpu()-start), 3))


def audit(out, destination, jobs, follow):
    start, wall = cpu(), monotonic()
    plan = run.manifest()
    destination.mkdir(parents=True, exist_ok=False)
    pending, done = {}, {}
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        while True:
            state = json.loads((out / "checkpoint.json").read_text())
            if state["identity"]["plan"] != run.FROZEN:
                raise ValueError("wrong protocol")
            for key, entry in state["slots"].items():
                if key not in pending:
                    pending[key] = pool.submit(audit_worker, out, key, entry["sha256"])
            end = not follow or state["status"] != "running"
            for key, f in pending.items():
                if key not in done and (f.done() or end):
                    done[key] = f.result()
                    run.save(destination / (key + ".json"), done[key])
                    print(key, done[key]["attempts"], flush=True)
            if end:
                break
            sleep(4)
    run.validate_checkpoint(out, plan, state)
    if {k: v["sha256"] for k, v in done.items()} != {
            k: v["sha256"] for k, v in state["slots"].items()}:
        raise ValueError("checkpoint changed during replay")
    totals = dict(slots=len(done), cpu_ms=1000*(cpu()-start), wall_ms=1000*(monotonic()-wall))
    run.save(destination / "total.json", totals)
    print(totals)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--follow", action="store_true", help="start while the pass is still running")
    args = parser.parse_args()
    audit(args.archive, args.out, args.jobs, args.follow)
