"""Frozen M13 challenge pass. Run from orbit-evolution-lab with a fresh --out."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess
from time import monotonic

import calibrate
from oel import weighted_kernel
from oel._worker import command
from oel.generate import canonical
from oel.record import ROOT, cpu
from protocol.freeze import verify

PLAN_PATH = ROOT / "protocol" / "discovery.json"
FROZEN = "8d0f4c21186786c7803eca0fa26c21d6c78cf749ca45ce5a051d1c73b58287ff"
CARRY = {"Directed", "Inherit"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def manifest():
    from background import proof_data
    plan = json.loads(PLAN_PATH.read_text())
    if digest(PLAN_PATH) != FROZEN or plan["protocol"] != verify():
        raise ValueError("discovery protocol drift")
    for source, expected in plan["sources"].items():
        if digest(ROOT / source) != expected:
            raise ValueError(f"worker drift in {source}")
    groups = {r["code"]: r for r in proof_data.population() if r["split"] != "evaluation"}
    for task in plan["schedule"]:
        row = groups[int(task["machine"])]
        if (row["family"] != task["group"] or
                row["split"] != ("retired" if task["cohort"] == "rapid" else "development")):
            raise ValueError("ineligible scanner")
    return plan


def request_for(plan, task, method, carry):
    # No identifier, prior verdict, proof, score or target order in the request.
    return dict(data=calibrate.scan.transitions(int(task["machine"])), method=method,
                seconds=plan["seconds"], seed=task["seed"], probes=calibrate.PLAN["probes"],
                audit=calibrate.PLAN["audit"], library=carry.get(method, []) if method in CARRY else [])


def name(task, method):
    return f'{task["position"]:02}-{method}'


def write_atomic(path, data):
    temp = path.with_suffix(path.suffix + ".part")
    with temp.open("wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    temp.replace(path)


def save(path, obj):
    write_atomic(path, (canonical(obj) + "\n").encode())


def load_raw(out, key):
    with gzip.open(out / (key + ".json.gz"), "rt") as stream:
        return json.load(stream)


def proof_pending(result, fixed):
    if result["verdict"] == "verified":
        return True
    for a in result["attempts"]:
        if fixed:
            evidence = a.get("evidence")
            if isinstance(evidence, dict) and (
                    evidence.get("kind") == "proof" or
                    a["kind"] in ("corrected", "width") and "seed" not in evidence):
                return True
        elif a.get("packet", {}).get("kind") == "proof":
            return True
    return False


def launch(out, key, request, argv, fds):
    start = monotonic()
    run = subprocess.run(argv, input=canonical(request).encode(), cwd=ROOT, pass_fds=fds,
                         capture_output=True, timeout=480)
    elapsed = monotonic() - start
    if run.returncode:
        raise RuntimeError(f"{key} worker failed: {run.stderr[:1024]!r}")
    result = json.loads(run.stdout)
    allowed = {"verified", "timeout", "exhausted"}
    if request.get("work_limit") is not None:
        allowed.add("work_limit")
    if result["verdict"] not in allowed:
        raise ValueError("unexpected worker status")
    # Commit each completed worker independently before the next position.
    raw = b'{"request":' + canonical(request).encode() + b',"result":' + run.stdout.strip() + b'}'
    path = out / (key + ".json.gz")
    write_atomic(path, gzip.compress(raw, compresslevel=2, mtime=0))
    return entry_for(path, result, request["method"], elapsed)


def entry_for(path, result, method, elapsed):
    return dict(sha256=digest(path), seconds=elapsed, verdict=result["verdict"],
                cpu_ms=result["cpu_ms"], attempted=len(result["attempts"]),
                library=result.get("library", []),
                review=proof_pending(result, method == "Fixed"))


def recover(out, plan, state):
    """Recover atomically written workers interrupted before the barrier commit."""
    from discovery_replay import check_slot
    allowed = {name(t, m): m for t in plan["schedule"] for m in plan["methods"]}
    for path in out.glob("*.json.gz"):
        key = path.name[:-8]
        if key not in allowed:
            raise ValueError("unexpected worker log")
        if key not in state["slots"]:
            raw = load_raw(out, key)
            check_slot(raw["request"], raw["result"])
            # The independent archive has CPU time. Wall time is unavailable.
            state["slots"][key] = entry_for(path, raw["result"], allowed[key], None)
    validate_checkpoint(out, plan, state)


def check_pair(out, first):
    """Compare at equal work. The two CPU-limited lengths can differ."""
    left, right = (load_raw(out, name(first, m))["result"]["attempts"]
                   for m in ("Reset", "Inherit"))
    if not left or not right or any(a["version"] != b["version"] for a, b in zip(left, right)):
        raise ValueError("initial empty-library proposals diverged")
    return min(len(left), len(right))


def validate_checkpoint(out, plan, state):
    """Check the prefix and the carry chain before allowing a restart."""
    records = state["slots"]
    keys = [name(task, m) for task in plan["schedule"] for m in plan["methods"]]
    if set(records) - set(keys):
        raise ValueError("unknown slot")
    carry, gap = {}, False
    for task in plan["schedule"]:
        if gap and any(name(task, m) in records for m in plan["methods"]):
            raise ValueError("missing earlier position")
        for method in plan["methods"]:
            key = name(task, method)
            if key not in records:
                gap = True
                continue
            entry = records[key]
            if entry["sha256"] != digest(out / (key+".json.gz")):
                raise ValueError("damaged worker log")
            raw = load_raw(out, key)
            result = raw["result"]
            if (raw["request"] != request_for(plan, task, method, carry)
                    or entry["library"] != result.get("library", [])
                    or entry["verdict"] != result["verdict"]
                    or entry["attempted"] != len(result["attempts"])
                    or entry["cpu_ms"] != result["cpu_ms"]
                    or entry["review"] != proof_pending(result, method == "Fixed")):
                raise ValueError("inconsistent checkpoint")
            if method in CARRY:
                carry[method] = entry["library"]
        if task["position"] == 1 and not gap:
            check_pair(out, task)


def run_schedule(out, plan, state, *, interrupt_after=None):
    """Only complete slots commit. A restart pairs the same requests and seeds."""
    checkpoint = out / "checkpoint.json"
    records, carry = state["slots"], {}
    if any(entry["review"] for entry in records.values()):
        return "review"
    # Context variables do not propagate to arbitrary threads. Resolve the
    # private command and pinned, read-only handles in the prebuild parent.
    argv, fds = command("slot"), weighted_kernel.pass_fds()
    with ThreadPoolExecutor(max_workers=len(plan["methods"])) as pool:
        for task in plan["schedule"]:
            pending = {}
            for method in plan["methods"]:
                key = name(task, method)
                if key not in records:
                    req = request_for(plan, task, method, carry)
                    pending[key] = pool.submit(launch, out, key, req, argv, fds)
            errors = []
            for key, future in pending.items():
                try:
                    records[key] = future.result()
                except Exception as exc:
                    errors.append(f"{key}: {exc!r}")
                save(checkpoint, state)
            if errors:
                raise RuntimeError(str(errors))
            if task["position"] == 1:
                check_pair(out, task)
            batch = [records[name(task, m)] for m in plan["methods"]]
            if pending:
                print(task["position"], task["machine"],
                      [(v["verdict"], v["attempted"]) for v in batch], flush=True)
            if any(v["review"] for v in batch):
                return "review"
            carry = {m: records[name(task, m)]["library"] for m in CARRY}
            if interrupt_after == task["position"]:
                return "interrupted"
    return "complete"


def run(out, *, resume=False):
    plan = manifest()
    identity = dict(plan=FROZEN, environment=calibrate.environment(),
                    launcher=digest(Path(__file__)),
                    transitions=[calibrate.scan.transitions(int(t["machine"])) for t in plan["schedule"]])
    out.mkdir(parents=True, exist_ok=resume)
    with (out / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        path = out / "checkpoint.json"
        if resume:
            state = json.loads(path.read_text())
            if state["identity"] != identity:
                raise ValueError("run specification changed")
            if state["status"] in ("complete", "review", "error"):
                raise ValueError("closed run")
            recover(out, plan, state)
        else:
            state = dict(identity=identity, slots={}, sessions=[], status="running")
        start, wall = cpu(), monotonic()
        session = {}
        state["sessions"].append(session)
        save(path, state)
        try:
            with weighted_kernel.prebuild() as setup:
                session.update(setup=setup, setup_ms=1000*(cpu()-start))
                save(path, state)
                state["status"] = run_schedule(out, plan, state)
        except Exception as exc:
            state.update(status="error", error=str(exc)[:1024])
            raise
        finally:
            session.update(cpu_ms=1000*(cpu()-start), wall_ms=1000*(monotonic()-wall),
                           peak_child_rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
            save(path, state)
        print(state["status"], len(state["slots"]), "slots", session, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    run(args.out, resume=args.resume)
