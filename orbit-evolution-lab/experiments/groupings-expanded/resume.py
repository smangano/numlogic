"""Replay only unfinished certificates, keeping the first report and shared CPU cap."""

from fractions import Fraction
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

from check import _cpu, eligible, encode, require
from prove import MODULES, ROOT


def resume(directory):
    start, wall = _cpu(), monotonic()
    first = (directory / "replay.json").read_bytes()
    prior = json.loads(first)
    report = json.loads((directory / "comparison.json").read_bytes())
    require(not prior["complete"] and prior["code"] == report["code"] == 1494, "wrong replay")
    require(not (directory / "resume.json").exists(), "refusing to overwrite a replay")
    require(prior["budget_seconds"] == 1800, "unexpected CPU budget")
    last = prior["commands"][-1]
    require(last["returncode"] == 1 and last["command"][-1] == "Proof021.lean"
            and "maximum recursion depth" in last["output"], "unexpected replay interruption")
    certs = prior["certificates"]
    require(sorted(k for c in certs for k in c["keys"]) == sorted(report["champions"]),
            "certificate slots changed")
    require([c["checked"] for c in certs] == [True]*21 + [False]*4, "wrong checkpoint")
    out = dict(complete=False, original_sha256=sha256(first).hexdigest(),
               prior_cpu=prior["cpu_seconds"], commands=[], checked=[])
    limit = start + prior["budget_seconds"] - out["prior_cpu"]

    def run(*args):
        allowance = math.floor(limit - _cpu()) - 1
        require(allowance >= 1, "CPU exhausted")

        def constrain():
            resource.setrlimit(resource.RLIMIT_CPU, (allowance, allowance))

        before = _cpu()
        step = dict(command=[Path(args[0]).name, *args[1:]], cpu_limit=allowance)
        out["commands"].append(step)
        p = subprocess.run(args, cwd=work, env=env, preexec_fn=constrain,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, timeout=4*allowance + 30)
        step.update(returncode=p.returncode, output=p.stdout[-4096:], cpu_seconds=_cpu()-before)
        require(p.returncode == 0 and _cpu() < limit, str(step))
        return p.stdout.strip()

    try:
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            env = dict(os.environ, LEAN_PATH=str(work))
            shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
            tools = Path(run("lean", "--print-prefix")) / "bin"
            require(run(str(tools/"lean"), "--version") == prior["toolchain"], "toolchain changed")
            sources = [(m, ROOT/"lean", prior["sources"][m], None) for m in MODULES]
            sources.extend((c["module"], directory, c["sha256"], c) for c in certs)
            for name, folder, digest, cert in sources:
                src = (folder/f"{name}.lean").read_bytes()
                require(sha256(src).hexdigest() == digest, f"{name} changed")
                if cert and cert["checked"]:
                    continue
                print("Checking", name, flush=True)
                (work/f"{name}.lean").write_bytes(src)
                extra = ("-DmaxRecDepth=16384", "-DmaxHeartbeats=10000000") if cert else ()
                stdout = run(str(tools/"lean"), "-j1", "-s65536", "-T10000000", *extra,
                             "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean")
                if cert:
                    names = ["bound", "realized"] + [
                        f"excludes{i}" for i in range(len(cert["words"]))]
                    expected = [f"'Test1494.{t}' depends on axioms: [propext, Quot.sound]"
                                for t in names]
                    require(sorted(stdout.splitlines()) == sorted(expected), "unexpected axioms")
                require(run(str(tools/"leanchecker"), "-v", name) == f"replaying {name}",
                        "kernel replay failed")
                out["checked"].append(name)
        require(all(x[k]["status"] in ("absent", "witness") for x in report["comparisons"]
                    for k in ("forward", "reverse", "versus_peer")), "unresolved comparison")
        out["eligible_after_replay"] = [
            x["key"] for x in report["comparisons"]
            if eligible(Fraction(x["rate"]), list(map(Fraction, x["direct_rates"])),
                        complete=True, witness_verified="word" in x["forward"],
                        archive_clear=x["forward"].get("archive_clear", False))]
        require(_cpu() < limit, "CPU exhausted")
        out["complete"] = True
    except Exception as exc:
        out["error"] = str(exc)
        raise
    finally:
        out.update(cpu_seconds=_cpu()-start, elapsed_seconds=monotonic()-wall)
        (directory/"resume.json").write_bytes(encode(out) + b"\n")
    print("Combined verification complete", out["eligible_after_replay"])


if __name__ == "__main__":
    resume(Path(sys.argv[1]))
