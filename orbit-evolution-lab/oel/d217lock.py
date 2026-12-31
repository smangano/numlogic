"""Initial-phase version of claude/review/checks/scanner_locks.py.

The local fact is conditional on the input residue. No claim about reaching
that residue, about higher bits, or about global repetition follows here.
"""

from . import d214apply, d216lean, scanner, weighted_kernel


def validate(plan):
    if (type(plan) is not dict or set(plan) != {"kind", "width", "period"}
            or type(plan["kind"]) is not str or plan["kind"] != "lock"):
        raise ValueError("a lock needs only kind, width and period")
    for key in ("width", "period"):
        if type(plan[key]) is not int or not 1 <= plan[key] <= 6:
            raise ValueError(f"lock {key} must be between 1 and 6")


def _block_tick(table, width, word):
    # Start in state zero at each tick. One dropped emission leaves exactly
    # one additional bit to inspect. Both possible emissions must agree.
    q = output = 0
    for i in range(width):
        q, bit = table[2*q + ((word >> i) & 1)]
        output |= bit << i
    last = table[2*q][1]
    if last != table[2*q+1][1]:
        return None
    return (output >> 1) | (last << (width-1))


def search(rows, plan):
    """First numeric prefix with the requested first return, independent at every tick."""
    validate(plan)
    table = scanner.table(rows)
    width, period = plan["width"], plan["period"]
    for p in range(1 << width):
        path = [p]
        for _ in range(period):
            word = _block_tick(table, width, path[-1])
            if word is None:
                break
            path.append(word)
            if word == p:
                if len(path) == period+1:
                    args = dict(width=width, period=period, prefix=p, path=path)
                    return dict(status="candidate", args=args, trace=[dict(args, tested=p+1)])
                break
    trace = dict(width=width, period=period, tested=1 << width, prefix=None, path=[])
    return dict(status="miss", args=None, trace=[trace])


def _source(args):
    """Generate a local theorem. Lean independently checks both inputs at every step."""
    if type(args) is not dict or set(args) != {"width", "period", "prefix", "path"}:
        raise ValueError("invalid lock certificate")
    k, t, p, path = (args[key] for key in ("width", "period", "prefix", "path"))
    validate(dict(kind="lock", width=k, period=t))
    if (type(p) is not int or type(path) is not list or len(path) != t+1
            or any(type(w) is not int or not 0 <= w < (1 << k) for w in path)
            or path[0] != p or path[-1] != p or p in path[1:-1]):
        raise ValueError("invalid lock path")
    lines = [
        "import D216Task",
        "import D217Lock",
        "open SmallMachineSlow",
        f"theorem D217.locked (x : Nat) (hx : x % 2^{k} = {p}) :",
        f"    run D216.code x {t} % 2^{k} = {p} := by",
        f"  have h0 : run D216.code x 0 % 2^{k} = {p} := hx",
    ]
    for i, (a, b) in enumerate(zip(path, path[1:])):
        lines.extend([
            f"  have h{i+1} : run D216.code x {i+1} % 2^{k} = {b} :=",
            f"    D217Lock.step D216.valid {k} {a} {b} (run D216.code x {i}) h{i} (by decide +kernel)",
        ])
    return "\n".join([*lines, f"  exact h{t}", ""]).encode()


def compile_support(compile_module, replay, args, *, module="D217LockFact"):
    """Add only D217.locked to a workspace containing an audited D216Task."""
    if module not in ("D217LockFact", "D217Facts"):
        raise ValueError("invalid support module")
    source = _source(args)
    compile_module("D217Lock", (d216lean._LEAN / "D217Lock.lean").read_bytes())
    compile_module(module, source, candidate=True)
    replay(["D217Lock", module])
    d214apply._audit(compile_module, module, ["D217.locked"])


def verify(task, args):
    """Check the candidate on this exact table. Success earns local credit only."""
    challenge = d216lean.task_source(task)
    _source(args)
    with weighted_kernel._workspace() as (_, compile_module, replay):
        compile_module("SmallMachineSlow", d216lean._slow())
        compile_module("SmallMachineBound", weighted_kernel._core("SmallMachineBound"))
        compile_module("D216Bank", (d216lean._LEAN / "D216Bank.lean").read_bytes())
        compile_module("D216Task", challenge.encode())
        replay(["SmallMachineSlow", "SmallMachineBound", "D216Bank", "D216Task"])
        d214apply._audit(compile_module, "D216Task", ["D216.rows", "D216.valid"])
        compile_support(compile_module, replay, args)
