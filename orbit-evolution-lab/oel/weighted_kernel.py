"""Private Lean bridge. Entry point is weighted.check, which validates all data."""

from contextlib import contextmanager, ExitStack
from contextvars import ContextVar
from hashlib import sha256
from itertools import islice
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


_REPO = Path(__file__).resolve().parents[2]
_PIN = "leanprover/lean4:v4.29.0"
_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Exact source closure. Only the generic prefix of Slow is admitted.
_MODULES = {
    "SmallMachineSlow": "bf8f92a84287a62dc55108694dfce0301f00d3180154a8daf4c8d97edcc3d15b",
    "SmallMachineBound": "f560d51f16ae40ff06e262f750266d8e15af78ce7a7570762784a0c53725fd1b",
    "SmallMachinePump": "a2b87fe79c69b834c6adfae7a78da390aa496cd9aba2a9f4936eb755b86a3ce0",
    "SmallMachineGrowth": "2bc8ecfc8ff4ea7ea2988527cf442f79269487a2636345021d2edc6a57f8b179",
    "SmallMachineCost": "096dbdba0c52ee93243f93dd18a44b54aea827f95526d6d7ecca253617b1da3a",
}


def _core(name):
    path = _REPO / "lean" / (name + ".lean")
    if name == "SmallMachineSlow":
        # Stop immediately after NoRepeat.escapes, before example certificates.
        with path.open("rb") as source:
            data = b"".join(islice(source, 90)) + b"end SmallMachineSlow\n"
    else:
        data = path.read_bytes()
    if sha256(data).hexdigest() != _MODULES[name]:
        raise RuntimeError(f"{name} changed since the M11 dependency audit")
    return data


def _source(code, args, evidence):
    # Only exact int and list-of-int fields from weighted.check are interpolated.
    m = len(args["weights"])
    root = 1 if args["first"] else m
    j, k, n = args["delay"], args["gap"], args["extra"]
    nodes = ",\n".join(f"  ⟨{a}, {b}, {x}, {z}, {s}, {v}⟩"
                       for a, b, x, z, s, v in evidence["nodes"])
    negation = "" if evidence["small"] else "¬ "
    source = f"""import SmallMachineCost
open SmallMachineCost SmallMachineBound SmallMachineSlow

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def rule : Rule := ⟨{m}, {root}, {args['weights']}, {args['first']}, {args['last']}⟩
def cert : Cert := ⟨{code}, {j}, {k}, {n}, rule, {evidence['bad']}, [
{nodes}]⟩

theorem checked : Valid cert := by decide +kernel
theorem repeats : Cycles {code} := checked.cycles
theorem exceptions : {negation}(∀ y ∈ List.range (2^({k}+{n})),
    cost rule rule.root (run {code} y {k}) ≤ cost rule rule.root y) := by decide +kernel

#print axioms repeats
#print axioms exceptions
"""
    if evidence["small"]:
        source += f"""
theorem nonincrease (x : Nat) :
    cost rule rule.root (run {code} (run {code} x {j}) {k}) ≤
      cost rule rule.root (run {code} x {j}) := by
  by_cases h : 2^({k}+{n}) ≤ run {code} x {j}
  · exact checked.drop x h
  exact exceptions _ (List.mem_range.mpr (Nat.lt_of_not_ge h))

#print axioms nonincrease
"""
    return source


def _audit(output, small):
    names = ["repeats", "exceptions"] + (["nonincrease"] if small else [])
    check_axioms(output, names)


def check_axioms(output, names):
    """Require one axiom report per expected theorem and only standard Lean axioms."""
    lines = output.splitlines()
    if len(lines) != len(names):
        raise RuntimeError(f"unexpected Lean report: {output[:500]}")
    for line, name in zip(lines, names):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        if line.startswith(prefix) and line.endswith("]"):
            if set(line[len(prefix):-1].split(", ")) <= _AXIOMS:
                continue
        raise RuntimeError(f"unaudited axioms: {line[:500]}")


@contextmanager
def _workspace(*, timeout=120):
    """Fresh Lean directory and pinned, single-threaded compiler."""
    if (_REPO / "lean-toolchain").read_text().strip() != _PIN:
        raise RuntimeError("Lean toolchain pin changed since the M11 dependency audit")
    with TemporaryDirectory(prefix="oel-weighted-") as tmp:
        folder = Path(tmp).resolve()
        if os.pathsep in str(folder):
            raise RuntimeError("invalid Lean search path")
        env = {k: os.environ[k] for k in ("PATH", "HOME", "ELAN_HOME") if k in os.environ}
        env.update(LEAN_PATH=str(folder), LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=_PIN)

        def run(*command, candidate=False):
            try:
                result = subprocess.run(command, cwd=folder, env=env, timeout=timeout,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        encoding="utf-8")
            except (OSError, subprocess.TimeoutExpired) as err:
                raise RuntimeError(f"failed to run {command[0]}: {err}") from err
            if result.returncode:
                # A failed comparison may also be reported when the compiler
                # exhausts memory. Never charge such a failure to the evidence.
                errors = [s for s in result.stdout.splitlines() if "error:" in s]
                if candidate and errors and all(
                    "error: Tactic `decide` failed" in s for s in errors
                ):
                    raise ValueError("Lean rejected the credit table or exception check")
                raise RuntimeError(f"{command[0]} failed: {result.stdout[:1200]}")
            return result.stdout

        bin_dir = Path(run("lean", "--print-prefix").strip()) / "bin"
        lean = bin_dir / "lean"
        if run(lean, "--short-version").strip() != _PIN.split(":v")[1]:
            raise RuntimeError(f"expected {_PIN}")
        flags = ("-j1", "-M8192", "-DwarningAsError=true", "-o")

        def compile_module(name, source, *, candidate=False):
            src = name + ".lean"
            (folder / src).write_bytes(source)
            return run(lean, *flags, name + ".olean", src, candidate=candidate)

        def check_modules(modules):
            replayed = run(bin_dir / "leanchecker", "-v", *modules)
            if sorted(replayed.splitlines()) != sorted("replaying " + m for m in modules):
                raise RuntimeError(f"unexpected Lean replay: {replayed[:500]}")

        yield folder, compile_module, check_modules


# Only the trusted calibration launcher and its workers share descriptors.
# Neither the proof format nor the stand-alone verifier supplies this context.
_GENERIC = ContextVar("oel_generic_modules", default=None)


def _objects(fds):
    # pread leaves the file offsets unchanged for sibling checkers.
    data = [os.pread(fd, os.fstat(fd).st_size, 0) for fd in fds]
    digest = sha256(b"".join(sha256(b).digest() for b in data)).hexdigest()
    return data, digest


def pass_fds():
    ctx = _GENERIC.get()
    return ctx[0] if ctx else ()


def worker_args():
    ctx = _GENERIC.get()
    if not ctx:
        return []
    fds, digest = ctx
    return ["--generic-fd", ",".join(map(str, fds)), digest]


@contextmanager
def worker(args):
    """Receive the private launcher context independently of submitted data."""
    ctx = None
    if args:
        if len(args) != 3 or args[0] != "--generic-fd":
            raise RuntimeError("invalid generic module arguments")
        fds = tuple(int(n) for n in args[1].split(","))
        if len(set(fds)) != len(_MODULES) or len(fds) != len(_MODULES) or min(fds) < 3:
            raise RuntimeError("invalid generic module descriptors")
        ctx = fds, args[2]
    token = _GENERIC.set(ctx)
    try:
        yield
    finally:
        _GENERIC.reset(token)


@contextmanager
def prebuild():
    """Compile and replay the five generic modules once per calibration."""
    with ExitStack() as files:
        with _workspace() as (folder, compile_module, check_modules):
            for name in _MODULES:
                compile_module(name, _core(name))
            check_modules(_MODULES)
            fds = tuple(files.enter_context((folder / (name + ".olean")).open("rb")).fileno()
                        for name in _MODULES)
            _, digest = _objects(fds)
        # The build folder is gone. Only the read-only object handles survive.
        token = _GENERIC.set((fds, digest))
        try:
            yield {"modules": list(_MODULES), "sha256": digest}
        finally:
            _GENERIC.reset(token)


def replay(code, args, evidence):
    """Check a new claim. Stand-alone runs rebuild and replay the full closure."""
    with _workspace() as (folder, compile_module, check_modules):
        ctx = _GENERIC.get()
        if ctx is None:
            for name in _MODULES:
                compile_module(name, _core(name))
        else:
            fds, expected = ctx
            data, digest = _objects(fds)
            if digest != expected:
                raise RuntimeError("generic Lean objects differ from the audited prebuild")
            for name, obj in zip(_MODULES, data):
                _core(name)
                (folder / (name + ".olean")).write_bytes(obj)
        output = compile_module("Claim", _source(code, args, evidence).encode(), candidate=True)
        _audit(output, evidence["small"])
        check_modules(["Claim"] if ctx else [*_MODULES, "Claim"])
