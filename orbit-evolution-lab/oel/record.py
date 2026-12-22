"""Archive a single attempt. Run the producer and referee in fresh processes."""

import argparse
import json
from pathlib import Path
import resource
import subprocess
import sys
from time import process_time

from .__main__ import read


ROOT = Path(__file__).resolve().parent.parent


def cpu():
    child = resource.getrusage(resource.RUSAGE_CHILDREN)
    return process_time() + child.ru_utime + child.ru_stime


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, allow_nan=False) + "\n", encoding="utf-8")


def invoke(action, *args):
    start = cpu()
    run = subprocess.run([sys.executable, "-B", "-m", "oel", action, *args],
                         cwd=ROOT, capture_output=True, text=True, timeout=360)
    ms = round(1000 * (cpu() - start))
    if run.returncode:
        raise RuntimeError(f"{action} failed after {ms} CPU ms: {run.stderr}")
    return json.loads(run.stdout), ms


def record(out, candidate, *, probes=(), supplied=None, dependencies=()):
    """Keep the submitted claim even when a tool fails. Never overwrite a run."""
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    proposal = out / "claim.json"
    evidence = out / "evidence.json"
    save(proposal, candidate)
    details = {"format": "oel.record.v1", "measurement": "supplied",
               "evidence": "generated" if supplied is None else "assisted",
               "probes": list(probes), "dependencies": [], "production_ms": 0}
    flags = []
    for index, packet in enumerate(dependencies):
        path = out / f"dependency-{index}.json"
        save(path, packet)
        flags.extend(["--dependency", path])
        details["dependencies"].append(path.name)
    try:
        if supplied is None:
            options = [part for x in probes for part in ("--probe", str(x))]
            packet, details["production_ms"] = invoke("produce", proposal, *options)
        else:
            packet = supplied
        save(evidence, packet)
        result, details["checking_ms"] = invoke("check", proposal, evidence, *flags)
        details["result"] = result
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        details["error"] = str(exc)
        raise
    finally:
        save(out / "record.json", details)
    return details


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("claim")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--dependency", action="append", default=[])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--evidence", help="replay supplied evidence as assisted")
    mode.add_argument("--probe", type=int, action="append", default=[])
    args = parser.parse_args()
    try:
        if any(x < 0 for x in args.probe):
            parser.error("probes must be natural numbers")
        supplied = read(args.evidence) if args.evidence else None
        if args.evidence and supplied is None:
            parser.error("null evidence")
        result = record(args.out, read(args.claim), probes=args.probe, supplied=supplied,
                        dependencies=[read(p) for p in args.dependency])
        print(json.dumps(result, allow_nan=False))
    except (ValueError, OSError, RuntimeError, RecursionError, subprocess.TimeoutExpired) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
