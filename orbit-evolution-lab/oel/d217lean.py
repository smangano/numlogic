"""Check generated, closed D2.17 modules at a host-specified type."""

import re
from hashlib import sha256
from subprocess import TimeoutExpired

from . import d214apply, d216gate, d216lean, d27lean, weighted_kernel


# Same statement as D215Direct.lean. No part of the proof lives in the host.
CLOCK = """import Std
namespace D216
def Target : Prop :=
  ∀ (p s : Nat → Nat) (g n : Nat),
    p (s 0) < g →
    (∀ i, i < n → p (s (i+1)) = (p (s i) + 1) % g) →
    s n = s 0 → g ∣ n
end D216
"""


def target(task):
    if type(task) is dict and task == {"goal": "clock"}:
        return CLOCK
    return d216lean.task_source(task)


def render(trace, *, supported=False, credit=False):
    """Only compiler output can reach this trusted renderer."""
    source = ["import D217Facts" if supported else "import D216Task"]
    if credit:
        source.append("import D218Fold")
    return _module(trace, source, "Proposal")


def _module(trace, imports, namespace):
    source = [*imports, "", "namespace " + namespace]
    mapping = {}
    for decl in trace:
        source += ["", decl["statement"], *decl["lines"]]
        for i in range(len(decl["lines"]) + 1):
            mapping[len(source) - len(decl["lines"]) + i] = (decl["name"], i)
    return "\n".join([*source, "", "end " + namespace, ""]), mapping


def _diagnose(exc, mapping, module="D217Proof"):
    # Do not mistake a missing tool, import failure or broken replay for a
    # refuted submission. Accept diagnostics only from generated declarations.
    if isinstance(exc.__cause__, TimeoutExpired):
        raise d216gate.ResourceLimit("Lean compilation timed out") from exc
    error = re.search(re.escape(module) + r"\.lean:(\d+):\d+: error: (.*)", str(exc), re.S)
    if not error or int(error[1]) not in mapping:
        raise exc
    name, line = mapping[int(error[1])]
    message = error[2].split(module + ".lean:", 1)[0].strip()
    where = f"{name}, " + (f"proof line {line}" if line else "declaration")
    if any(s in message for s in ("maximum number of heartbeats", "deterministic timeout",
                                  "deep recursion detected", "maximum recursion depth",
                                  "out of memory", "stack overflow")):
        raise d216gate.ResourceLimit(where + ": Lean resource limit") from exc
    if message.startswith(("internal exception", "PANIC", "unknown module")):
        raise exc
    # Retain the actual first goal/diagnostic, without ANSI text or paths.
    raise ValueError(f"{where}: {message[:640]}") from exc


def _support():
    """Keep only the generic local price facts. Omit both global conclusions."""
    source = d27lean._SUPPORT.read_bytes()
    if sha256(source).hexdigest() != "94090bb572d6854fb416a1bd21a3c198e6b9348a2bd8970ee5acd184505d4d76":
        raise RuntimeError("D2.17 price support changed")
    return (source[:source.index(b"theorem Valid.width_bound")] +
            source[source.index(b"theorem fits "):source.index(b"theorem Valid.cycles")] +
            b"end OELPrice\n")


def facts(rows, args):
    """Use the D2.7 generator only through the local credit check."""
    prefix, marker, _ = d27lean.render_table(rows, args).partition("theorem nonincrease ")
    if not marker or not prefix.endswith(":= by decide +kernel\n\n"):
        raise RuntimeError("unexpected price certificate format")
    x = "x"
    for _ in range(args["gap"]):
        x = f"(tick D216.code {x})"
    return "import D216Task\n" + prefix + f"""
namespace D217
def cost (x : Nat) := price reader 0 x
theorem dropCost (x : Nat) : cost {x} ≤ cost x := checked.nonincrease x
theorem fitsCost (x : Nat) : x < 2 ^ cost x :=
  Nat.lt_of_lt_of_le (fits x)
    (Nat.pow_le_pow_right (by decide) (width_le checked.2.2.1 0 x))
end D217
"""


def _local_facts(task, kind, evidence, compile_module, replay):
    """A bad solver packet is a broken run, never a bad user lemma."""
    if kind in ("lock", "window"):
        from . import d217lock, d217window
        adapter = d217lock if kind == "lock" else d217window
        adapter.compile_support(compile_module, replay, evidence, module="D217Facts")
        return
    for name in ("SmallMachinePump", "SmallMachineGrowth"):
        compile_module(name, weighted_kernel._core(name))
    compile_module("OELPrice", _support())
    compile_module("D217Facts", facts(task["rows"], evidence).encode())
    replay(["SmallMachinePump", "SmallMachineGrowth", "OELPrice", "D217Facts"])
    d214apply._audit(compile_module, "D217Facts", ["checked", "D217.dropCost", "D217.fitsCost"])


def prepare(task, evidence, plan, compile_module, replay, *, credit):
    """Compile fixed imports once. Each proof gets a distinct module."""
    scanner = task["goal"] != "clock"
    challenge = target(task)
    modules = []
    if credit:
        compile_module("D218Fold", (d216lean._LEAN / "D218Fold.lean").read_bytes())
        modules.append("D218Fold")
    if scanner:
        compile_module("SmallMachineSlow", d216lean._slow())
        compile_module("SmallMachineBound", weighted_kernel._core("SmallMachineBound"))
        compile_module("D216Bank", (d216lean._LEAN / "D216Bank.lean").read_bytes())
        modules += ["SmallMachineSlow", "SmallMachineBound", "D216Bank"]
    compile_module("D216Task", challenge.encode())
    replay([*modules, "D216Task"])
    if scanner:
        d214apply._audit(compile_module, "D216Task", ["D216.rows", "D216.valid"])
    if evidence is not None:
        try:
            if plan["kind"] in ("block", "counter"):
                from . import d220lean
                d220lean.compile_support(task, plan, evidence, compile_module, replay, fold_ready=credit)
            else:
                _local_facts(task, plan["kind"], evidence, compile_module, replay)
        except ValueError as exc:
            raise RuntimeError("solver premise failed independent replay") from exc


def replay_program(trace, compile_module, replay, *, supported, conditional, credit,
                   module="D217Proof", checked="D217Checked"):
    """Only a trace freshly compiled by the host may enter this function."""
    source, mapping = render(trace, supported=supported, credit=credit)
    try:
        compile_module(module, source.encode())
    except RuntimeError as exc:
        _diagnose(exc, mapping, module)
    premise = "Proposal.pending → " if conditional else ""
    check = f"theorem D217.checked : {premise}D216.Target := Proposal.accepted"
    compile_module(checked, f"import {module}\n{check}\n".encode())
    replay([module, checked])
    names = ["Proposal.u_" + d["name"] for d in trace[:-1] if d["kind"] != "premise"]
    if premise:
        names.append("Proposal.pending")
    d214apply._audit(compile_module, checked,
                     [*names, "Proposal.accepted", "D217.checked"])


def verify(task, proposal, evidence=None, *, credit=False):
    """Recompile the packet here. No caller-supplied trace or text is trusted."""
    from . import d217lang
    scanner = task["goal"] != "clock"
    trace = d217lang.compile_proof(proposal, scanner=scanner, credit=credit)
    if (evidence is not None) != ("using" in proposal):
        raise RuntimeError("missing or unexpected evidence")
    with weighted_kernel._workspace() as (_, compile_module, replay):
        prepare(task, evidence, proposal.get("using"), compile_module, replay, credit=credit)
        replay_program(trace, compile_module, replay, supported=evidence is not None,
                       conditional="assuming" in proposal, credit=credit)
        if credit:
            from . import d218audit
            return d218audit.audit(compile_module, trace)
