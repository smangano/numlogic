"""Freeze and run the grouping pilot. No repository or host volume in either export."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import zlib

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
sys.path.insert(0, str(LAB))
from oel.grouping_search import ATTEMPTS, BANDS, RUNS, digest, encode

IMAGE = "sha256:1c734ccc667dc73c156e6f9f00c6325728c77577949cd794544e05630b0ed83a"
FILES = ("__init__", "scanner", "products", "coverage", "grouping_reader",
         "grouping_product", "grouping_graph", "grouping_policy",
         "grouping_edits", "grouping_search")
PREFIX = 32
FROZEN = HERE / "freeze.json"


def export():
    modules = []
    for name in FILES:
        src = (LAB / "oel" / (name + ".py")).read_text()
        if name == "coverage":
            src = src[:src.index("def example_reader(")]
        if name == "products":
            src = src[src.index("class Counterexample"):src.index("def _nat(")]
        modules.append(("oel" if name == "__init__" else "oel." + name, src))
    return modules


def freeze():
    paths = [HERE / file for file in ("PROTOCOL.md", "pilot.py", "worker.py", "compare.py",
                                     "prove.py", "custody/SHA256")]
    paths += [LAB / "oel" / (name + ".py") for name in (*FILES, "grouping_replay")]
    paths += [LAB.parent / "lean" / (name + ".lean") for name in (
        "SmallMachineSlow", "SmallMachineRegular", "OELCoverage", "OELCoverageIndex",
        "OELGrouping", "OELGroupingMoves")]
    paths.append(LAB.parent / "lean-toolchain")
    if not (HERE / "custody/SHA256").read_text().strip():
        raise ValueError("custody commitment missing")
    return dict(image=IMAGE, code=1494, fixed=5, bands=list(BANDS),
                runs=[list(x) for x in RUNS], attempts=ATTEMPTS, prefix=PREFIX,
                python=sys.version, source=digest(export()), files={
                    str(p.relative_to(LAB.parent)): hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in paths})


def worker(code, fixed, count, root):
    # Two independent packings. No volumes, Docker socket or network interface.
    request = dict(code=code, fixed=fixed, attempts=count, modules=export())
    script = (HERE / "worker.py").read_text()
    cmd = ["docker", "run", "--pull=never", "--rm", "-i", "--network", "none",
           "--read-only", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
           "--user", "65534:65534", "--pids-limit", "16", "--memory", "3g",
           "--entrypoint", "/usr/bin/python3", IMAGE, "-IBS", "-c", script]
    # Retain complete packets even if a later run aborts.
    packets = root / f"packets-{count}.partial"
    with packets.open("xb+") as output:
        subprocess.run(cmd, input=encode(request), stdout=output, check=True,
                       timeout=26*120+600)
        output.seek(0)

        def packet():
            n = int.from_bytes(output.read(8), "big")
            if n <= 0:
                raise ValueError("missing output packet")
            return json.loads(zlib.decompress(output.read(n)))

        for arm, seed in RUNS:
            result = packet()
            if (result["arm"], result["seed"], result["code"], result["budget"]) != (
                    arm, seed, code, count):
                raise ValueError("run order changed")
            yield result
        audit = packet()
        if audit["violations"] or audit["source"] != digest(request["modules"]) or output.read():
            raise ValueError("worker export failed audit")
        yield audit
    packets.unlink()


def save_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def launch(root, code, fixed, attempts):
    root.mkdir()
    start = time.monotonic()
    manifest = dict(code=code, attempts=attempts, runs=[], image=IMAGE, prefix_cpu=0,
                    prefix_wall=0, source=digest(export()), prefix={})
    if code == 1494:
        manifest["freeze"] = digest(json.loads(FROZEN.read_text()))
    with tempfile.TemporaryDirectory() as tmp:
        checks = worker(code, fixed, PREFIX, root)
        for arm, seed in RUNS:
            result = next(checks)
            if result["stop"] == "cpu":
                raise TimeoutError("prefix timed out")
            manifest["prefix"][f"{arm}-{seed}"] = digest(result["attempts"])
            manifest["prefix_cpu"] += result["cpu"]
            manifest["prefix_wall"] += result["elapsed"]
        manifest["prefix_audit"], = checks
        (Path(tmp) / "decoy.json").write_text("invalid input")
        batch = worker(code, fixed, attempts, root)
        fresh = {}
        for arm, seed in RUNS:
            name = f"{arm}-{seed}"
            result = next(batch)
            log = result["attempts"]
            if digest(log[:PREFIX]) != manifest["prefix"][name]:
                raise ValueError("proposal prefix differs between clean exports")
            if arm in ("random", "neutral", "evolution"):
                for row in log:
                    if row["kind"] == "fresh" and (arm != "random" or row["attempt"] <= 16):
                        key = seed, row["attempt"]
                        if fresh.setdefault(key, row["draw"]) != row["draw"]:
                            raise ValueError("uncoupled fresh draw")
            data = encode(result)
            (root / (name+".json.gz")).write_bytes(gzip.compress(data, compresslevel=6, mtime=0))
            manifest["runs"].append(dict(name=name, sha256=hashlib.sha256(data).hexdigest(),
                                         cpu=result["cpu"], elapsed=result["elapsed"],
                                         attempts=len(log), distinct=len(result["archive"]),
                                         stop=result["stop"], winners=result["winners"]))
        manifest["audit"], = batch
    manifest["elapsed"] = time.monotonic() - start
    save_json(root / "manifest.json", manifest)
    print("Locked", len(RUNS), "runs in", root, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["control", "freeze", "launch"])
    parser.add_argument("directory", type=Path, nargs="?")
    args = parser.parse_args()
    if args.mode == "freeze":
        if FROZEN.exists():
            raise FileExistsError(FROZEN)
        save_json(FROZEN, freeze())
    elif args.directory is None:
        parser.error("choose a new output directory")
    elif args.mode == "control":
        launch(args.directory, 21566, 3, 40)
    else:
        if freeze() != json.loads(FROZEN.read_text()):
            raise ValueError("frozen sources or tools changed")
        launch(args.directory, 1494, 5, ATTEMPTS)
