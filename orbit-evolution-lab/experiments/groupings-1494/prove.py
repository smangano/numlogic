"""Resource-bounded, deduplicated kernel replay of locked grouping finalists."""

from hashlib import sha256
import math
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
from time import monotonic, process_time

from oel.grouping_replay import emit_proof

ROOT = Path(__file__).resolve().parents[3]
MODULES = ("SmallMachineSlow", "SmallMachineRegular", "OELCoverage",
           "OELCoverageIndex", "OELGrouping", "OELGroupingMoves")


def _cpu():
    child = resource.getrusage(resource.RUSAGE_CHILDREN)
    return process_time() + child.ru_utime + child.ru_stime


def prove(code, finalists, directory, cpu_seconds):
    """Map string keys to (result, iterable of integer words to exclude).

    Call synchronously from a single-threaded verifier with no competing
    children. Charge Python and waited-for children, including failed jobs.
    Return an incomplete report on any error. Never substitute a runner-up.
    """
    begin, clock = _cpu(), monotonic()
    limit = begin + cpu_seconds
    directory = Path(directory)
    report = dict(complete=False, code=code, budget_seconds=cpu_seconds,
                  certificates=[], commands=[], sources={})

    def remaining():
        seconds = limit - _cpu()
        if seconds <= 0:
            raise TimeoutError("verification CPU exhausted")
        return seconds

    def run(*args):
        # RLIMIT_CPU uses whole seconds. Reserve one additional second for
        # timer granularity, reaping and recording the result.
        seconds = math.floor(remaining()) - 1
        if seconds < 1:
            raise TimeoutError("insufficient verification CPU for a child")

        def constrain():
            resource.setrlimit(resource.RLIMIT_CPU, (seconds, seconds))

        started, wall = _cpu(), monotonic()
        step = dict(command=[Path(args[0]).name, *args[1:]], cpu_limit=seconds)
        report["commands"].append(step)
        try:
            p = subprocess.run(args, cwd=work, env=env, preexec_fn=constrain,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               text=True, timeout=4*seconds + 30)
            step.update(returncode=p.returncode, output=p.stdout[-4096:])
            remaining()
            if p.returncode:
                raise ValueError(f"{step['command']} failed with status {p.returncode}")
            return p.stdout.strip()
        finally:
            step.update(cpu_seconds=_cpu() - started, elapsed_seconds=monotonic() - wall)

    def check(name):
        stdout = run(str(bin_dir / "leanchecker"), "-v", name)
        if stdout != f"replaying {name}":
            raise ValueError(f"missing or unexpected checker output for {name}")

    def compile_module(name):
        return run(str(bin_dir / "lean"), "-j1", "-s65536", "-T10000000",
                   "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean")

    try:
        if not finalists or not math.isfinite(cpu_seconds) or not 0 < cpu_seconds <= 1800:
            raise ValueError("expected finalists and a positive remaining CPU budget ≤ 1800")
        directory.mkdir(parents=True, exist_ok=True)
        if any(directory.glob("Proof*.lean")):
            raise ValueError("stale proof directory")
        # Group by the entire emitted submission before adding the union of
        # requested exclusions. Different witness tables require separate checks.
        grouped = {}
        for key, (result, words) in sorted(finalists.items()):
            remaining()
            base = emit_proof(code, result)
            keys, merged, _ = grouped.setdefault(base, ([], set(), result))
            keys.append(key)
            for word in words:
                word = tuple(word)
                if any(type(m) is not int for m in word):
                    raise ValueError("non-integer symbol")
                merged.add(word)
        for k, (keys, words, result) in enumerate(grouped.values()):
            remaining()
            name = f"Proof{k:03d}"
            words = sorted(words)
            source = emit_proof(code, result, words).encode()
            (directory / f"{name}.lean").write_bytes(source)
            report["certificates"].append(dict(module=name, keys=keys, words=words,
                sha256=sha256(source).hexdigest(), rows=len(result.cuts), checked=False))
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            env = dict(os.environ, LEAN_PATH=str(work))
            shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
            bin_dir = Path(run("lean", "--print-prefix")) / "bin"
            report["toolchain"] = run(str(bin_dir / "lean"), "--version")
            for name in MODULES:
                source = (ROOT / "lean" / f"{name}.lean").read_bytes()
                report["sources"][name] = sha256(source).hexdigest()
                (work / f"{name}.lean").write_bytes(source)
                compile_module(name)
                check(name)
            for cert in report["certificates"]:
                name = cert["module"]
                source = (directory / f"{name}.lean").read_bytes()
                if sha256(source).hexdigest() != cert["sha256"]:
                    raise ValueError("proof input changed")
                (work / f"{name}.lean").write_bytes(source)
                output = compile_module(name)
                theorems = ["bound", "realized"] + [
                    f"excludes{i}" for i in range(len(cert["words"]))]
                expected = [f"'Test{code}.{t}' depends on axioms: [propext, Quot.sound]"
                            for t in theorems]
                if sorted(output.splitlines()) != sorted(expected):
                    raise ValueError("unexpected dependencies or missing theorem")
                check(name)
                cert["checked"] = True
        remaining()
        report["complete"] = True
    except Exception as error:
        report["error"] = f"{type(error).__name__}: {error}"
    report.update(cpu_seconds=_cpu() - begin, elapsed_seconds=monotonic() - clock)
    if report["cpu_seconds"] >= cpu_seconds:
        report.update(complete=False, error="verification CPU exhausted")
    return report
