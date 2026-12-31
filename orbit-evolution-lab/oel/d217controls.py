"""Public examples written by hand. The compiler and proof worker do not import them."""

from copy import deepcopy

from .d216controls import rows


def definition(name, params, value):
    return dict(name=name, params=params, type="Nat", value=value)


def lemma(name, params, claim, proof):
    return dict(name=name, params=params, type=claim, proof=proof)


def clock(*, expose_step=False):
    # Adapted from D215Direct.lean. The key lemma is stated for *any*
    # sequence of labels. The run and labeling function only enter at use.
    reading = definition("reading", [["p", "fn(Nat,Nat)"], ["s", "fn(Nat,Nat)"],
                                     ["j", "Nat"]], "p(s(j))")
    # D2.18 attribution control: name an arithmetic step otherwise left to omega.
    extras = []
    previous = "ih(auto)"
    if expose_step:
        extras.append(lemma("weaken", [["i", "Nat"], ["m", "Nat"], ["h", "i+1<=m"]],
                            "i<=m", [["exact", "Nat.le_trans(Nat.le_succ(i),h)"]]))
        previous = "ih(weaken(k,n,hi))"
    phase = lemma("phase", [
        ["u", "fn(Nat,Nat)"], ["g", "Nat"], ["n", "Nat"],
        ["start", "u(0) < g"],
        ["step", "allN(lambda t: implies(t<n, u(t+1) == (u(t)+1)%g))"]],
        "allN(lambda i: implies(i<=n, u(i) == (u(0)+i)%g))", [
            ["intro", "i", "hi"],
            ["induct", "i", "k", "ih",
             [["exact", "Eq.symm(Nat.mod_eq_of_lt(start))"]],
             [["rw", "step(k,hi)", previous, "Nat.mod_add_mod", "Nat.add_assoc"]]]])
    cancel = lemma("cancel", [["a", "Nat"], ["n", "Nat"], ["g", "Nat"],
                              ["same", "a == (a+n)%g"]], "divides(g,n)", [
        ["have", "total", "Nat.mod_add_div(a+n,g)"],
        ["rw_at", "total", "-same"],
        ["exact", "pair(infer,Eq.symm(Nat.add_left_cancel(total)))"]])
    return dict(kind="proof", defs=[reading], lemmas=[*extras, phase, cancel], proof=[
        ["intro", "p", "s", "g", "n", "start", "step", "ret"],
        ["have", "last", "phase(reading(p,s),g,n,start,step,n,Nat.le_refl(n))"],
        ["unfold_at", "last", "reading"],
        ["rw_at", "last", "ret"],
        ["exact", "cancel(p(s(0)),n,g,last)"]])


def half():
    # The measure and its induction are part of the proposal, even though
    # this particular example has an easier proof directly on x.
    size = definition("size", [["x", "Nat"]], "2*x+1")
    copies = lemma("copies", [["x", "Nat"]], "scan(code,0,x) == x", [
        ["strong", "x", "z", "ih", None, [
            ["cases", "zero", "z == 0",
             [["rw", "zero", "scan_zero"], ["decide"]],
             [["have", "digit", "allBit(lambda b: out(code,0,b) == Fin.val(b))", [["decide"]]],
              ["have", "stay", "allBit(lambda b: next(code,0,b) == 0)", [["decide"]]],
              ["have", "hf", "Flushes(code)", [["exact", "valid"]]],
              ["rw", "scan_step(hf)", "digit", "stay", "ih(z//2,auto)"],
              ["unfold", "low"], ["change", "z%2+2*(z//2)==z"], ["omega"]]]]]])
    drop = lemma("drop", [["x", "Nat"]], "size(tick(code,x)) <= size(x)", [
        ["unfold", "size", "tick"], ["rw", "copies"], ["omega"]])
    bounded = lemma("bounded", [["x", "Nat"]], "allN(lambda i: run(code,x,i)<=x)", [
        ["intro", "i"],
        ["have", "top", "cap(funN(lambda j: size(run(code,x,j))),funN(lambda j: drop(run(code,x,j))),i)"],
        ["have", "base", "run(code,x,0)==x", [["rfl"]]],
        ["unfold_at", "top", "size"], ["omega"]])
    return dict(kind="proof", defs=[size], lemmas=[copies, drop, cap(), bounded], proof=[
        ["exact", "pair(valid,funN(lambda x: repeat_of_bounded(pair(x,bounded(x)))))"]])


def cap():
    # A separately reusable induction principle. Its proof sees no scanner.
    return lemma("cap", [["f", "fn(Nat,Nat)"],
                        ["h", "allN(lambda j: f(j+1)<=f(j))"]],
                "allN(lambda t: f(t)<=f(0))", [
        ["intro", "t"], ["induct", "t", "k", "ih",
                         [["exact", "Nat.le_refl(f(0))"]],
                         [["exact", "Nat.le_trans(h(k),ih)"]]]])


def bridge(plan):
    # Same two-tick premise as D2.14. Here a sliding maximum bounds all ticks.
    ceiling = definition("ceiling", [["x", "Nat"]], "max(cost(x),cost(tick(code,x)))")
    drop = lemma("drop", [["x", "Nat"]], "ceiling(tick(code,x))<=ceiling(x)", [
        ["have", "stride", "dropCost(x)"], ["unfold", "ceiling"], ["omega"]])
    bounded = lemma("bounded", [["x", "Nat"]], "allN(lambda i: run(code,x,i)<=2**ceiling(x))", [
        ["intro", "i"],
        ["have", "top", "cap(funN(lambda j: ceiling(run(code,x,j))),funN(lambda j: drop(run(code,x,j))),i)"],
        ["have", "base", "run(code,x,0)==x", [["rfl"]]],
        ["rw_at", "top", "base"],
        ["have", "le", "cost(run(code,x,i))<=ceiling(x)", [
            ["unfold_at", "top", "ceiling"], ["unfold", "ceiling"], ["omega"]]],
        ["exact", "Nat.le_trans(Nat.le_of_lt(fitsCost(run(code,x,i))),Nat.pow_le_pow_right(auto,le))"]])
    return dict(kind="proof", using=plan, defs=[ceiling], lemmas=[drop, cap(), bounded], proof=[
        ["exact", "pair(valid,funN(lambda x: repeat_of_bounded(pair(2**ceiling(x),bounded(x)))))"]])


def escape():
    # Rebuild the shift argument of SmallMachineSlow.Increases.bound. None
    # of Increases, its lemmas or this particular potential are in the grammar.
    credit = definition("credit", [["q", "State"]], "2-Fin.val(q)")
    initial = lemma("initial", [], "allState(lambda q: credit(q)<=flush(code,q))", [["decide"]])
    edge = lemma("edge", [],
                 "allState(lambda q: allBit(lambda b: 2*Fin.val(b)+credit(q)"
                 "<=out(code,q,b)+2*credit(next(code,q,b))))", [["decide"]])
    lower = lemma("lower", [["x", "Nat"]],
                  "allState(lambda q: 2*x+credit(q)<=scan(code,q,x))", [
        ["strong", "x", "z", "ih", None, [
            ["intro", "q"],
            ["cases", "zero", "z==0",
             [["rw", "zero", "scan_zero"], ["have", "start", "initial(q)"], ["omega"]],
             [["have", "hf", "Flushes(code)", [["exact", "valid"]]],
              ["rw", "scan_step(hf)"],
              ["have", "tail", "ih(z//2,auto,next(code,q,low(z)))"],
              ["have", "here", "edge(q,low(z))"],
              ["have", "bitval", "Fin.val(low(z))==z%2", [["rfl"]]], ["omega"]]]]]])
    growth = lemma("growth", [["x", "Nat"]], "x<tick(code,x)", [
        ["have", "bound", "lower(x,0)"], ["have", "first", "credit(0)==2", [["decide"]]],
        ["unfold", "tick"], ["omega"]])
    orbit = lemma("orbit", [["t", "Nat"]], "t<=run(code,0,t)", [
        ["induct", "t", "k", "ih", [["omega"]],
         [["rw", "run"], ["have", "rise", "growth(run(code,0,k))"], ["omega"]]]])
    return dict(kind="proof", defs=[credit], lemmas=[initial, edge, lower, growth, orbit], proof=[
        ["have", "esc", "Escapes(code,0)", [
            ["intro", "b"],
            ["have", "later", "allN(lambda t: implies(b+1<=t,b<run(code,0,t)))",
             [["intro", "t", "ht"], ["have", "floor", "orbit(t)"], ["omega"]]],
            ["exact", "pair(b+1,later)"]]],
        ["exact", "pair(0,esc)"]])


def examples():
    clock_task = dict(goal="clock")
    original = clock()
    yield "clock", "A return on a clock", clock_task, original, "proved"
    broken = deepcopy(original)
    broken["lemmas"][0]["type"] = "allN(lambda i: implies(i<=n, u(i) == (u(0)+i+1)%g))"
    yield "broken", "Shift the phase by one", clock_task, broken, "rejected"
    missing = deepcopy(original)
    missing["lemmas"].pop()
    yield "missing", "Remove the cancellation lemma", clock_task, missing, "rejected"
    yield "half", "Bound the price on halving", dict(rows=rows(7998), goal="cycles"), half(), "proved"
    yield "escape", "Build a growth proof from the rows", dict(rows=rows(21566), goal="escape"), escape(), "proved"
    yield "swap", "Request repetition from the growth proof", dict(rows=rows(21566), goal="cycles"), escape(), "rejected"
    partial = dict(kind="sketch", reader=[1, 2, 3, None, 4, 4, None, None, 3, 2], gap=2, limit=6)
    task = dict(rows=rows(315), goal="cycles")
    yield "sketch", "Complete three missing transitions", task, partial, "proved"
    yield "short", "Stop after five completions", task, dict(partial, limit=5), "miss"
    yield "bridge", "Use two prices to bound every tick", task, bridge(partial), "proved"
    shortcut = bridge(partial)
    shortcut["defs"][0]["value"] = "cost(x)"
    yield "stride", "Forget the second price", task, shortcut, "rejected"


def local_examples():
    for key, label, code, plan, status in (
        ("window", "Halving over four ticks", 7998, dict(kind="window", gap=4), "proved"),
        ("wide", "Four ticks can cross the ceiling", 14247, dict(kind="window", gap=4), "miss"),
        ("low", "Five low bits return after six ticks", 13814,
         dict(kind="lock", width=5, period=6), "partial"),
        ("low2", "Two low bits return after two ticks", 40338,
         dict(kind="lock", width=2, period=2), "partial"),
    ):
        yield key, label, dict(rows=rows(code), goal="cycles"), plan, status
