"""Public controls from Claude's D2.18 review and a split D2.17 proof."""

from copy import deepcopy

from . import d217controls, d218
from .d216controls import rows
from .d217controls import lemma


def half():
    # Turn the one-tick estimate and the conversion back to input order into
    # separate tasks. The inductive argument stays in the parent program.
    original = d217controls.half()
    copies, drop, cap, _ = original["lemmas"]
    decrease = "allN(lambda y: size(tick(code,y))<=size(y))"
    reflect = "allN(lambda y: allN(lambda z: implies(size(z)<=size(y),z<=y)))"
    parent = dict(kind="proof", defs=original["defs"], lemmas=[cap],
                  assuming=decrease + " & " + reflect, proof=[
                      ["intro", "both"], ["obtain", ["step", "order"], "both"],
                      ["constructor"], ["exact", "valid"], ["intro", "x"],
                      ["apply", "repeat_of_bounded"], ["apply", "Exists.intro(x)"],
                      ["intro", "i"],
                      ["have", "top", "cap(funN(lambda j: size(run(code,x,j))),"
                       "funN(lambda j: step(run(code,x,j))),i)"],
                      ["exact", "order(x,run(code,x,i),top)"]])
    proofs = [
        dict(kind="proof", defs=[], lemmas=[copies, drop], proof=[["exact", "drop"]]),
        dict(kind="proof", defs=[], lemmas=[], proof=[
            ["intro", "y", "z", "le"], ["unfold_at", "le", "size"], ["omega"]]),
    ]
    return parent, proofs


def examples():
    controls = {key: (task, p) for key, _, task, p, _ in d218.examples()}
    task, bridge = controls["bridge"]
    idle = lemma("discovery", [["x", "Nat"]], "run(code,x,0)==x", [["rfl"]])
    dead = ["have", "idle", "discovery(0)"]
    bridge["lemmas"].append(idle)
    bridge["proof"].insert(0, dead)
    yield "idle", "315 · A reference with no effect", task, bridge, []
    assume = dict(kind="proof", defs=[], lemmas=[idle], assuming="Cycles(code)",
                  proof=[["intro", "h"], dead, ["exact", "h"]])
    yield "assume", "315 · Assume the target", task, assume, []
    void = dict(kind="proof", defs=[], lemmas=[], assuming="False",
                proof=[["intro", "h"], ["exact", "False.elim(h)"]])
    yield "void", "315 · Assume a contradiction", task, void, []
    task, phase = controls["phase"]
    yield "phase", "40338 · First frozen zero", task, phase, []
    width = deepcopy(phase)
    reader = next(d for d in width["defs"] if d["name"] == "heightRead")
    if reader["value"] != "(1-k*(1-b))*(1+tail(1-k))":
        raise RuntimeError("40338 height definition changed")
    reader["value"] = "(1-0*(k*(1-b)))*(1+tail(1-k))"
    yield "width", "40338 · Count every digit", task, width, []
    yield "half", "7998 · Close two obligations", dict(rows=rows(7998), goal="cycles"), *half()
