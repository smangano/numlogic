"""D2.16 trusted target and kernel replay. Never compile supplied source."""

from hashlib import sha256
from itertools import islice
from pathlib import Path

from . import d214apply, d27lean, scanner, weighted_kernel


_LEAN = Path(__file__).resolve().parents[1] / "lean"


def _slow():
    # Stop before the list of scanner-specific increasing certificates.
    with (weighted_kernel._REPO / "lean/SmallMachineSlow.lean").open("rb") as stream:
        prefix = b"".join(islice(stream, 139))
    if sha256(prefix).hexdigest() != "8827741cae5e8b8e0beb0f443bb9365cd9684f48a1c4f907ed4d65c7898d600c":
        raise RuntimeError("D2.16 scanner prefix changed")
    return prefix + b"\nend SmallMachineSlow\n"


def number(rows):
    return sum((2*q+b) * 6**i for i, (q, b) in enumerate(scanner.table(rows)))


def task_source(task):
    """The trusted task, never the proposal, selects the exact theorem."""
    if type(task) is not dict or set(task) != {"rows", "goal"}:
        raise ValueError("a task needs only rows and goal")
    rows, goal = task["rows"], task["goal"]
    c = number(rows)
    if goal == "cycles":
        statement = f"SmallMachineBound.Cycles {c}"
    elif goal == "escape":
        statement = f"∃ x : Nat, SmallMachineSlow.Escapes {c} x"
    else:
        raise ValueError("choose one of cycles or escape")
    # Bind every input digit in Lean as well as checking the packing in Python.
    digits = " ∧\n    ".join(
        f"SmallMachineSlow.row {c} {i//2} {i%2} = {2*q+b}"
        for i, (q, b) in enumerate(rows))
    return f"""import D216Bank

namespace D216
def code : Nat := {c}
theorem rows :
    {digits} := by decide +kernel
theorem valid : SmallMachineSlow.Flushes {c} := by decide +kernel
def Target : Prop := {statement}
end D216
"""


def _increasing(rows, args):
    w = args["credits"]
    if type(w) is not list or len(w) != 3 or any(type(i) is not int or i not in range(4) for i in w):
        raise ValueError("expected three credits in 0..3")
    a, b, d = w
    return f"""import D216Task

open SmallMachineSlow D216
theorem checked : Increases {number(rows)} (weights {a} {b} {d}) := by decide +kernel
theorem D216.accepted : D216.Target := ⟨0, (checked.noRepeat 0).escapes⟩
"""


def _price(rows, args):
    # No strings from proposals are spliced into a Lean file. D2.7
    # independently validates the integers and rebuilds all suffix credits.
    body = d27lean.render_table(rows, args)
    return "import D216Task\n" + body + "\ntheorem D216.accepted : D216.Target := cycles\n"


def verify(task, kind, evidence):
    """Compile the challenge first. Accept one exact type, never a disjunction."""
    challenge = task_source(task)
    if kind not in ("price", "increase", "term"):
        raise ValueError("unsupported evidence")
    if (kind == "price" and task["goal"] != "cycles" or
            kind == "increase" and task["goal"] != "escape"):
        raise ValueError("wrong method for target")
    with weighted_kernel._workspace() as (_, compile_module, replay):
        compile_module("SmallMachineSlow", _slow())
        compile_module("SmallMachineBound", weighted_kernel._core("SmallMachineBound"))
        compile_module("D216Bank", (_LEAN / "D216Bank.lean").read_bytes())
        compile_module("D216Task", challenge.encode())
        replay(["SmallMachineSlow", "SmallMachineBound", "D216Bank", "D216Task"])
        d214apply._audit(compile_module, "D216Task", ["D216.rows", "D216.valid"])
        if kind == "term":
            from . import d216gate
            d216gate.verify(compile_module, replay, evidence)
            return
        modules = []
        if kind == "price":
            for name in ("SmallMachinePump", "SmallMachineGrowth"):
                compile_module(name, weighted_kernel._core(name))
                modules.append(name)
            source = d27lean._SUPPORT.read_bytes()
            if sha256(source).hexdigest() != "94090bb572d6854fb416a1bd21a3c198e6b9348a2bd8970ee5acd184505d4d76":
                raise RuntimeError("D2.16 price support changed")
            compile_module("OELPrice", source)
            modules.append("OELPrice")
            artifact = _price(task["rows"], evidence)
        else:
            artifact = _increasing(task["rows"], evidence)
        compile_module("D216Proof", artifact.encode(), candidate=True)
        replay([*modules, "D216Proof"])
        d214apply._audit(compile_module, "D216Proof", ["checked", "D216.accepted"])
