"""Short width windows from the column construction of SmallMachine14247Window.

The producer uses ordinary lists rather than tries. Lean independently checks
every initial stack, both outgoing edges and the bound for the all-zero tail.
"""
from collections import deque

from . import d214apply, d216gate, d216lean, scanner, weighted_kernel


MAX_GAP = 4
MAX_STACKS = 3 ** MAX_GAP  # at most three choices per scanner


def validate(plan):
    if (type(plan) is not dict or set(plan) != {"kind", "gap"}
            or type(plan["kind"]) is not str or plan["kind"] != "window"
            or type(plan["gap"]) is not int or not 1 <= plan["gap"] <= MAX_GAP):
        raise ValueError("a window needs only kind and a gap of 1 to 4 ticks")


def _feed(table, stack, bit):
    updated = []
    for q in stack:
        q, bit = table[2*q + bit]
        updated.append(q)
    return tuple(updated), bit


def _start(table, gap, prefix):
    stack = ()
    for i in range(gap):
        stack, bit = _feed(table, stack, (prefix >> i) & 1)
        # A new scanner consumes this bit and drops its first emission.
        stack += (table[bit][0],)
    return stack


def _tail(table, stack):
    # Each active layer can append at most two flush bits on empty input.
    value = 0
    for i in range(2 * len(stack)):
        stack, bit = _feed(table, stack, 0)
        value += bit << i
    return value


def search(rows, plan):
    """Close all reachable stacks. A miss exhibits an actual width violation."""
    validate(plan)
    table = scanner.table(rows)
    gap = plan["gap"]
    reached = {}
    todo = deque()

    def visit(state, x, width):
        if state not in reached:
            if len(reached) >= MAX_STACKS:
                raise d216gate.ResourceLimit("window stack budget exhausted")
            reached[state] = (x, width)
            todo.append(state)

    for p in range(1 << gap):
        visit(_start(table, gap, p), p, gap)
    while todo:
        state = todo.popleft()
        x, width = reached[state]
        for bit in (0, 1):
            visit(_feed(table, state, bit)[0], x + (bit << width), width+1)

    worst = max(reached, key=lambda s: _tail(table, s))
    cap = _tail(table, worst).bit_length()
    witness = args = None
    if cap > gap:
        x, width = reached[worst]
        y = scanner.orbit(table, x, gap)[-1]
        if not x < 1 << width <= y:
            raise RuntimeError("window witness failed independent simulation")
        witness = dict(x=x, y=y, width=width)
    else:
        args = dict(gap=gap, cap=cap, stacks=[list(s) for s in reached])
    status = "candidate" if args is not None else "miss"
    return dict(status=status, args=args, trace=[dict(
        gap=gap, cap=cap, stacks=len(reached), outcome=status, witness=witness)])


def _source(args):
    if type(args) is not dict or set(args) != {"gap", "cap", "stacks"}:
        raise ValueError("expected a window certificate")
    gap, cap, stacks = args["gap"], args["cap"], args["stacks"]
    validate(dict(kind="window", gap=gap))
    if (type(cap) is not int or not 0 <= cap <= gap or type(stacks) is not list
            or not 1 <= len(stacks) <= min(MAX_STACKS, 3**gap)
            or any(type(s) is not list or len(s) != gap
                   or any(type(q) is not int or q not in range(3) for q in s)
                   for s in stacks)):
        raise ValueError("invalid stack table or tail bound")
    return f"""import D216Task
import D217Window

def stacks : List (List SmallMachineSlow.State) := {stacks}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked : D217Window.Valid D216.code {gap} {cap} stacks := by decide +kernel
theorem D217.windowBound (x n : Nat) (hx : x < 2^(n+{gap})) :
    SmallMachineSlow.run D216.code x {gap} < 2^(n+{cap}) :=
  checked.window D216.valid x n hx
"""


def _compile(compile_module, replay, source, *, standalone):
    name = "D217WindowProof" if standalone else "D217Facts"
    library = (d216lean._LEAN / "D217Window.lean").read_bytes()
    audited = ["checked", "D217.windowBound"]
    if standalone:
        source += "theorem D216.accepted : D216.Target := checked.cycles D216.valid\n"
        audited.append("D216.accepted")
    else:
        prefix, marker, _ = library.partition(b"-- Standalone conclusion.")
        if not marker or b"theorem Valid.cycles" in prefix:
            raise RuntimeError("unexpected generic window module")
        library = prefix + b"end D217Window\n"
    core = ["SmallMachinePump", "SmallMachineGrowth"]
    for module in core:
        compile_module(module, weighted_kernel._core(module))
    compile_module("D217Window", library)
    try:
        compile_module(name, source.encode(), candidate=True)
    except RuntimeError as exc:
        # Lean 4.29 distinguishes a proved false proposition from a
        # failure to decide. Do not absorb timeouts or tool failures.
        if (name + ".lean:" in str(exc)
                and "error: Tactic `decide` proved that the proposition" in str(exc)
                and str(exc).rstrip().endswith("is false")):
            raise ValueError("Lean rejected the window certificate") from exc
        raise
    replay([*core, "D217Window", name])
    d214apply._audit(compile_module, name, audited)


def compile_support(compile_module, replay, args, *, module="D217Facts"):
    """Expose the window inequality alone in an audited task workspace."""
    if module != "D217Facts":
        raise ValueError("invalid support module")
    _compile(compile_module, replay, _source(args), standalone=False)


def verify(task, args):
    """Require the exact scanner repetition goal and a fresh kernel replay."""
    challenge = d216lean.task_source(task)
    if task["goal"] != "cycles":
        raise ValueError("a width window can only prove repetition")
    source = _source(args)
    with weighted_kernel._workspace() as (_, compile_module, replay):
        compile_module("SmallMachineSlow", d216lean._slow())
        compile_module("SmallMachineBound", weighted_kernel._core("SmallMachineBound"))
        compile_module("D216Bank", (d216lean._LEAN / "D216Bank.lean").read_bytes())
        compile_module("D216Task", challenge.encode())
        replay(["SmallMachineSlow", "SmallMachineBound", "D216Bank", "D216Task"])
        d214apply._audit(compile_module, "D216Task", ["D216.rows", "D216.valid"])
        _compile(compile_module, replay, source, standalone=True)
