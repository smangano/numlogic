"""Bounded C/P searches for one three-state scanner at a time.

Run prepare once per process and work directory. CPU accounting includes
reaped child processes, so use a dedicated single worker for measurement.
No saved scanner-to-certificate lookup supplies search parameters.
"""

import atexit
from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from itertools import product
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, process_time
from types import ModuleType


_ROOT = Path(__file__).resolve().parents[2]
_ARCHIVE = _ROOT / "claude" / "machines"
_PIN = _ROOT / "lean-toolchain"
_SCRIPTS = ("show", "prove", "width_credit", "cost")
_MODULES = tuple("SmallMachine" + name for name in
                 ("Slow", "Pump", "Bound", "Growth", "Regular", "Cost", "Credit"))
_FLAGS = ("-j1", "-M2048", "-DwarningAsError=true")
_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def source_files():
    """Inputs outside orbitlab to bind to the experiment manifest."""
    return ([_PIN] + [_ARCHIVE / (name + ".py") for name in _SCRIPTS] +
            [_ROOT / "lean" / (name + ".lean") for name in _MODULES])


@lru_cache(maxsize=1)
def _scripts():
    """Load just the repository sources, including their sibling show import."""
    def load(name):
        path = _ARCHIVE / (name + ".py")
        module = ModuleType("orbitlab._archive_" + name)
        exec(compile(path.read_bytes(), str(path), "exec"), module.__dict__)
        return module

    # The standalone scripts use "from show import dec". Keep the substitution
    # local to the imports, preserving a caller's own module and sys.path.
    absent = object()
    old = sys.modules.get("show", absent)
    try:
        sys.modules["show"] = load("show")
        width, credit, cost = map(load, _SCRIPTS[1:])
    finally:
        if old is absent:
            sys.modules.pop("show", None)
        else:
            sys.modules["show"] = old
    del credit.DEPTH, cost.RULES
    return width, credit, cost


def _validate(code):
    if type(code) is not int or not 0 <= code < 6**6:
        raise ValueError("expected six base-six transition digits")


def width_pass(code: int) -> bool:
    """Exact presolver for a scanner already checked for a silent zero tail."""
    _validate(code)
    width = _scripts()[0]
    table = width.dec(code, 3)
    return any(width.certify(table, 3, 3, k, 6) for k in (3, 4))


def _grid(method):
    if method == "C":
        for depth in (1, 3, 5):
            yield {"depth": depth}
    elif method == "P":
        for j, k, h in product(range(3), (1, 2), (1, 2)):
            for w in product((1, 2, 3), repeat=2**h):
                yield {"j": j, "k": k, "weights": list(w)}
    else:
        raise ValueError("method must be C or P")


def _candidate(code, params):
    _, credit, cost = _scripts()
    try:
        if "depth" in params:
            return credit.make(code, params["depth"])
        return cost.certificate((code, params["j"], params["k"], 0,
                                 params["weights"], [], []))
    except ValueError as exc:
        # Only documented mathematical failures remove a candidate.
        if str(exc) == "Positive cycle in width constraints" or str(exc).startswith(
                tuple(f"{code}: {reason} at " for reason in
                      ("padding decreases cost", "insufficient credit", "final wire"))):
            return None
        raise


def _source(code, method, theorem, candidate):
    _, credit, cost = _scripts()
    if method == "C":
        rows, nodes = candidate
        header = "import SmallMachineCredit\nopen SmallMachineCredit\n"
        term = (f"Good.cycles (A := {credit.fmt(rows)}) (V := {credit.fmt(nodes)}) "
                "(by decide +kernel)")
    else:
        out = StringIO()
        with redirect_stdout(out):
            cost.lean([candidate])
        header = out.getvalue()
        term = "SmallMachineCost.every_code (by decide +kernel)"
    return (header + "\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\n"
            f"theorem {theorem} : SmallMachineBound.Cycles {code} :=\n  {term}\n"
            f"#print axioms {theorem}\n").encode("utf-8")


def _axioms(theorem, output):
    line = output.strip()
    if line == f"'{theorem}' does not depend on any axioms":
        return []
    prefix = f"'{theorem}' depends on axioms: ["
    if line.startswith(prefix) and line.endswith("]"):
        names = line[len(prefix):-1].split(", ")
        if set(names) <= _AXIOMS:
            return names
    raise ValueError(f"unexpected axiom report for {theorem}: {line[:500]}")


def _cpu():
    import resource
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return process_time() + children.ru_utime + children.ru_stime


class _Deadline(Exception):
    """The measured CPU allowance expired."""


def _run(folder, command, timeout=120):
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="1",
               ELAN_TOOLCHAIN=_PIN.read_text().strip())
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    result = subprocess.run(command, cwd=folder, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{command[0]} exited {result.returncode}: {result.stdout[:1200]}")
    return result.stdout


class _Kernel:
    """Build in a fresh namespace on every start, even on resumed jobs."""

    def __init__(self, work):
        self.work = work.resolve()
        if os.pathsep in str(self.work):
            raise ValueError("work directory cannot contain the Lean path separator")
        self.work.mkdir(parents=True, exist_ok=True)
        self.scratch = TemporaryDirectory(dir=self.work, prefix=".orbitlab-kernel-")
        self.folder = Path(self.scratch.name)

    def build(self):
        pin = _PIN.read_text().strip()
        shutil.copyfile(_PIN, self.folder / _PIN.name)
        self.bin = Path(_run(self.folder, ["lean", "--print-prefix"]).strip()) / "bin"
        lean = self.bin / "lean"
        if _run(self.folder, [lean, "--short-version"]).strip() != pin.split(":v")[-1]:
            raise RuntimeError(f"expected Lean toolchain {pin}")
        for name in _MODULES:
            src = name + ".lean"
            shutil.copyfile(_ROOT / "lean" / src, self.folder / src)
            _run(self.folder, [lean, *_FLAGS, "-o", name + ".olean", src])
        self.replay(_MODULES)
        return {"toolchain": pin, "version": _run(self.folder, [lean, "--version"]).strip(),
                "flags": list(_FLAGS), "dependencies": list(_MODULES)}

    def replay(self, modules, timeout=120):
        output = _run(self.folder, [self.bin / "leanchecker", "-v", *modules], timeout)
        if set(output.splitlines()) != {"replaying " + name for name in modules}:
            raise RuntimeError(f"unexpected module replay: {output[:500]}")

    def check(self, code, method, candidate, deadline):
        theorem = f"cycles{method}{code}"
        source = _source(code, method, theorem, candidate)
        digest = sha256(source).hexdigest()
        module = "Proof" + digest
        name = module + ".lean"
        (self.folder / name).write_bytes(source)
        # Never replay a stale .olean, even when two runs return the same proof.
        obj = self.folder / (module + ".olean")
        obj.unlink(missing_ok=True)

        def guard():
            remaining = deadline - _cpu()
            if remaining <= 0:
                raise _Deadline
            # Separate wall-time guard for a wedged process. Recheck CPU on
            # every return. Scheduler stalls alone are measurement errors.
            return max(5.0, 4 * remaining)

        output = _run(self.folder, [self.bin / "lean", *_FLAGS, "-o", obj.name, name], guard())
        axioms = _axioms(theorem, output)
        self.replay([module], guard())
        guard()
        path = self.work / "proofs" / name
        path.parent.mkdir(exist_ok=True)
        if path.is_symlink() or path.parent.is_symlink():
            raise ValueError(f"unexpected certificate symlink at {path}")
        if path.exists():
            if path.read_bytes() != source:
                raise ValueError(f"modified certificate at {path}")
        else:
            (self.folder / name).replace(path)
        return {"proof": path.relative_to(self.work).as_posix(), "sha256": digest,
                "theorem": theorem, "axioms": axioms}


_kernel = None


@atexit.register
def close():
    global _kernel
    if _kernel is not None:
        _kernel.scratch.cleanup()
        _kernel = None


def prepare(work: Path) -> dict:
    """Compile and replay exactly the dependencies of the two proof methods."""
    global _kernel
    close()
    _scripts.cache_clear()
    _scripts()
    kernel = _Kernel(work)
    try:
        info = kernel.build()
    except BaseException:
        kernel.scratch.cleanup()
        raise
    _kernel = kernel
    return info


def _attempt(code, method, work, limit, target=None):
    _validate(code)
    if not math.isfinite(limit) or limit < 0:
        raise ValueError("expected a nonnegative finite CPU allowance")
    start = monotonic()
    cpu = _cpu()
    deadline = cpu + limit
    result = {"status": "exhausted", "tried": 0}
    evidence = {}
    try:
        for params in _grid(method):
            if _cpu() >= deadline:
                raise _Deadline
            result["tried"] += 1
            candidate = _candidate(code, params)
            if target is not None and params != target:
                continue
            if candidate is None:
                if target is not None:
                    raise ValueError(f"failed to reconstruct control {code}")
                continue
            result["parameters"] = params
            if _kernel is None or _kernel.work != work.resolve():
                raise RuntimeError("prepare this work directory before replay")
            evidence = _kernel.check(code, method, candidate, deadline)
            result["status"] = "checked"
            break
        else:
            if target is not None:
                raise ValueError("control outside the search grid")
    except _Deadline:
        result["status"] = "timeout"
    except subprocess.TimeoutExpired as exc:
        if _cpu() >= deadline:
            result["status"] = "timeout"
        else:
            result.update(status="error", error=f"wall-time guard: {exc}")
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        result.update(status="error", error=str(exc))
    result["seconds"] = _cpu() - cpu
    result["elapsed"] = monotonic() - start
    if result["seconds"] > limit and result["status"] != "error":
        result["status"] = "timeout"
    if result["status"] == "checked":
        result.update(evidence)
    return result


def control(code: int, work: Path, limit: float) -> dict:
    """Time the grid through a specified historical witness, ignoring earlier hits."""
    if code == 2574:
        return _attempt(code, "C", work, limit, {"depth": 1})
    if code in (2457, 1710):
        weights = [2, 1] if code == 2457 else [3, 1, 3, 1]
        return _attempt(code, "P", work, limit,
                        {"j": 0, "k": len(weights) // 2, "weights": weights})
    raise ValueError("unknown M10 calibration control")


def search(code: int, method: str, work: Path, limit: float) -> dict:
    """One standalone search. Only a checked return within limit scores."""
    return _attempt(code, method, work, limit)
