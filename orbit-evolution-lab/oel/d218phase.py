"""Public 40338 practice proposal. Translate the existing proof, never import it.

Each helper builds ordinary data for the same grammar as the smaller examples.
All table identities, counts and inductions must be proved inside the proposal.
"""

from . import d218entry
from .d217controls import definition, lemma


def params(names):
    return [[name, "Nat"] for name in names.split()]


def fact(name, names, claim, proof):
    return lemma(name, params(names), claim, proof)


def eq(claim):
    return ["have", "eqn", claim, [["omega"]]]


def measures(p):
    """Defects and the first frozen zero. Both ignore the base bits."""
    for key, init, rule in (("d", "k-k", "k*(1-b)+tail(1-k*b)"),
                            ("height", "1-k", "(1-k*(1-b))*(1+tail(1-k))")):
        p["defs"].extend([
            definition(key+"Init", params("k"), init),
            definition(key+"Read", [["b", "Nat"], ["tail", "fn(Nat,Nat)"], ["k", "Nat"]], rule),
            definition(key, params("k x"), f"fold({key}Read,{key}Init,x,k)"),
            definition(key.upper()[0], params("x"), f"{key}(x%2,x//4)")])

    # These local equations are proved from the fold. A high padding zero
    # at the empty word does not contribute a defect.
    for key, k, even, odd in [
            ("d", 0, "d(1,x)", "d(1,x)"),
            ("d", 1, "1+d(1,x)", "d(0,x)"),
            ("height", 0, "1+height(1,x)", "1+height(1,x)"),
            ("height", 1, None, "1+height(0,x)")]:
        for b, rhs in enumerate((even, odd)):
            if rhs is None:
                # The W calculation never crosses the first frozen zero.
                continue
            z = "2*x" if b == 0 else "2*x+1"
            strict = (key, k, b) == ("d", 1, 0)
            steps = [
                ["have", "lo", f"({z})%2=={b}", [["omega"]]],
                ["have", "hi", f"({z})//2==x", [["omega"]]],
                ["unfold", key],
                ["rw", f"foldStep({key}Read,{key}Init,{z},auto)", "lo", "hi"],
                ["change", (f"{k*(1-b)}+d({1-k*b},x)=={rhs}" if key == "d" else
                            f"{1-k*(1-b)}*(1+height({1-k},x))=={rhs}")], ["omega"]]
            if b == 0 and not strict:
                steps = [["cases", "empty", "x==0", [["rw", "empty"], ["decide"]], steps]]
            p["lemmas"].append(lemma(key+str(k)+str(b), params("x") + ([["pos", "0<x"]] if strict else []),
                                     f"{key}({k},{z})=={rhs}", steps))

    p["lemmas"].append(fact("upper", "x", "d(1,2*x)<=1+d(1,x)", [
        ["cases", "empty", "x==0", [["rw", "empty"], ["decide"]],
         [["rw", "d10(x,auto)"], ["omega"]]]]))
    p["lemmas"].append(fact("near", "x", "(d(0,x)<=d(1,x)+1)&(d(1,x)<=d(0,x)+1)", [
        ["strong", "x", "z", "ih", None, [
            ["cases", "empty", "z==0", [["rw", "empty"], ["decide"]], [
                ["have", "tail", "ih(z//2,auto)"],
                ["cases", "even", "z%2==0", [
                    eq("z==2*(z//2)"), ["rw", "eqn", "d00", "d10(z//2,auto)"], ["omega"]], [
                    eq("z==2*(z//2)+1"), ["rw", "eqn", "d01", "d11"], ["omega"]]]]]]]]))

    # The four refined heads in SmallMachine40338Defect.count_scan.
    claim = ("(d(0,A(x))<=d(0,x))&((d(0,B(x))<=d(0,x))&"
             "((d(1,B(x))<=d(1,x))&(d(1,C(x))<=d(1,x))))")
    p["lemmas"].append(fact("heads", "x", claim, [
        ["strong", "x", "z", "ih", None, [
            ["cases", "empty", "z==0", [["rw", "empty"], ["decide"]], [
                ["have", "tail", "ih(z//2,auto)"],
                ["cases", "even", "z%2==0", [
                    ["have", "cross", "near(C(z//2))"],
                    ["have", "cap", "upper(C(z//2))"],
                    eq("z==2*(z//2)"),
                    ["rw", "eqn", "A0", "B0", "C0", "d00", "d00", "d10(z//2,auto)"],
                    ["have", "one", "allN(lambda j: 1+2*j==2*j+1)", [["intro", "j"], ["omega"]]],
                    ["rw", "one", "d01", "d11"], ["omega"]], [
                    eq("z==2*(z//2)+1"),
                    ["have", "one", "allN(lambda j: 1+2*j==2*j+1)", [["intro", "j"], ["omega"]]],
                    ["rw", "eqn", "A1", "B1", "C1", "one(B(z//2))", "one(A(z//2))",
                     "d00", "d01", "d01", "d11", "d11", "d11"], ["omega"]]]]]]]]))


def program():
    p = dict(kind="proof", defs=[], lemmas=[], proof=[])
    d218entry.add(p)
    measures(p)
    p["defs"].extend([
        definition("V", params("x"), "8*x+5*(x%4)-4"),
        definition("W", params("x"), "8*x+7-(x%4)"),
        dict(name="event", params=params("x"), type="Prop",
             value="(x<8)|someN(lambda y: good(y)&((x==V(y))|(x==W(y))))"),
        dict(name="wait", params=[], type="Prop",
             value="allN(lambda x: implies(good(x),someN(lambda t: event(run(code,x,t)))))"),
        dict(name="boundH", params=[], type="Prop",
             value="allN(lambda x: implies(good(x),someN(lambda m: allN(lambda t: H(run(code,x,t))<=m))))"),
    ])
    dynamics(p)
    digits(p)
    finish(p)
    return p


def on_good(name, claim, left, right):
    """Substitute x = 4*y + 1 or 4*y + 2, prove both cases universally."""
    def branch(r, body):
        return [eq(f"x==4*(x//4)+{r}"), ["rw", "eqn"], *body]
    return lemma(name, params("x") + [["ok", "good(x)"]], claim, [
        ["unfold_at", "ok", "good"],
        ["split", "ok", "res", branch(1, left), branch(2, right)]])


def dynamics(p):
    ls = p["lemmas"]
    for r, head, other in ((1, "B", "oddB"), (2, "A", "evenA")):
        x = f"4*y+{r}"
        y = f"{head}(y)//2"
        ls.extend([
            fact("phase"+str(r), "y", f"F({x})==4*({y})+{3-r}", [
                ["have", "par", other+"(y)"], ["rw", "F"+str(r)], ["omega"]]),
            fact("score"+str(r), "y", f"D({x})==d({r%2},y)", [
                ["have", "par", f"({x})%2=={r%2}", [["omega"]]],
                ["have", "div", f"({x})//4==y", [["omega"]]],
                ["unfold", "D"], ["rw", "par", "div"]]),
            fact("level"+str(r), "y", f"H({x})==height({r%2},y)", [
                ["have", "par", f"({x})%2=={r%2}", [["omega"]]],
                ["have", "div", f"({x})//4==y", [["omega"]]],
                ["unfold", "H"], ["rw", "par", "div"]]),
        ])
    for r, head, other in ((1, "B", "oddB"), (2, "A", "evenA")):
        x = f"4*y+{r}"
        y = f"{head}(y)//2"
        ls.extend([
            fact("drop"+str(r), "y", f"D(F({x}))<=D({x})", [
                ["have", "par", other+"(y)"], ["have", "laws", "heads(y)"],
                ["have", "lo", f"{head}(y)==2*({y})"+("+1" if r == 1 else ""), [["omega"]]],
                ["have", "same", f"d({r%2},{head}(y))==d({1-r%2},{y})", [
                    ["have", "wire", ("d11" if r == 1 else "d00")+f"({y})"],
                    ["rw_at", "wire", "-lo"], ["exact", "wire"]]],
                ["rw", "phase"+str(r), "score"+str(r), "score"+str(3-r)], ["omega"]]),
        ])
    ls.extend([
        on_good("nextGood", "good(F(x))",
                [["rw", "phase1"], ["unfold", "good"], ["omega"]],
                [["rw", "phase2"], ["unfold", "good"], ["omega"]]),
        on_good("drop", "D(F(x))<=D(x)", [["apply", "drop1"]], [["apply", "drop2"]]),
        lemma("stays", params("x t") + [["ok", "good(x)"]],
              "good(run(code,x,t))&(D(run(code,x,t))<=D(x))", [
                  ["induct", "t", "j", "ih", [["exact", "pair(ok,Nat.le_refl(D(x)))"]], [
                      ["obtain", ["prev", "le"], "ih"],
                      ["exact", "pair(nextGood(infer,prev),Nat.le_trans(drop(infer,prev),le))"]]]]),
    ])


def digits(p):
    """Generate the four three-wire calculations, including bare digits."""
    ls = p["lemmas"]
    for block, r, out, digit in (("V", 1, 1, 2), ("V", 2, 2, 5), ("W", 1, 2, 3), ("W", 2, 1, 5)):
        key = block + str(r)
        x = f"4*y+{r}"
        bits = [(digit >> j) % 2 for j in range(3)]
        suffix = ["", "", "", "y"]
        for j in reversed(range(3)):
            suffix[j] = f"(2*{suffix[j+1]}" + ("+1)" if bits[j] else ")")
        shape = f"4*{suffix[0]}+{out}"
        ls.append(fact("shape"+key, "y", f"{block}({x})=={shape}", [
            ["unfold", block], ["omega"]]))
        # Unroll just the actual scanner on the three low digits.
        head = "B" if out == 1 else "A"
        rewrites = []
        for bit in bits:
            rewrites.append(head+str(bit))
            head = {"A": "BC", "B": "CB", "C": "CA"}[head][bit]
        ls.append(fact("push"+key, "y", f"F({block}({x}))=={block}(F({x}))", [
            ["rw", "shape"+key, "F"+str(out), *rewrites, "F"+str(r)],
            ["have", "par", ("oddB" if r == 1 else "evenA")+"(y)"],
            ["unfold", block], ["omega"]]))
        for key0, measure, book, gain in [("d", "D", "score", int(block == "V")),
                                          ("height", "H", "level", 3)]:
            if measure == "H" and block == "V":
                continue
            counter = out % 2
            rules = []
            for j, bit in enumerate(bits):
                rule = key0+str(counter)+str(bit)
                if rule == "d10":
                    rule += f"({suffix[j+1]},auto)"
                rules.append(rule)
                counter = 1-counter*bit
            ls.append(fact(measure+key, "y", f"{measure}({block}({x}))=={measure}({x})+{gain}", [
                ["rw", "shape"+key, book+str(out), book+str(r), *rules], ["omega"]]))
    for block in ("V", "W"):
        for prefix, statement in (("push", f"F({block}(x))=={block}(F(x))"),
                                  ("D", f"D({block}(x))==D(x)+{int(block == 'V')}"),
                                  ("H", f"H({block}(x))==H(x)+3")):
            if prefix == "H" and block == "V":
                continue
            name = prefix+block
            ls.append(on_good(name, statement, [["apply", name+"1"]], [["apply", name+"2"]]))
        ls.append(lemma("run"+block, params("x t")+[["ok", "good(x)"]],
                        f"run(code,{block}(x),t)=={block}(run(code,x,t))", [
                            ["induct", "t", "j", "ih", [["rfl"]], [
                                ["change", f"F(run(code,{block}(x),j))=={block}(F(run(code,x,j)))"],
                                ["rw", "ih", f"push{block}(infer,And.left(stays(x,j,ok)))"]]]]))


def finish(p):
    """Induct on defect, then on the bound for this unparsed copy.

    A V consumes one defect. A W may cost nothing but restoring it adds
    three to every later barrier. The inner induction is restarted *only*
    after a strict defect drop. This is the minimum-defect argument with
    the two minima expressed as nested induction.
    """
    def prop(name, names, claim):
        return dict(name=name, params=params(names), type="Prop", value=claim)
    p["defs"].extend([
        prop("returns", "x", "someN(lambda t: run(code,run(code,x,t),4)==run(code,x,t))"),
        prop("under", "x m", "allN(lambda t: H(run(code,x,t))<=m)"),
        prop("closed", "a", "allN(lambda x: implies(good(x),implies(D(x)<=a,returns(x))))"),
        prop("inner", "a m", "allN(lambda x: implies(good(x),implies(D(x)<=a,implies(under(x,m),returns(x)))))"),
    ])
    ls = p["lemmas"]
    ls.extend([
        lemma("later", params("x t")+[["hit", "returns(run(code,x,t))"]], "returns(x)", [
            ["obtain", ["j", "ret"], "hit"], ["unfold", "returns"],
            ["apply", "Exists.intro(t+j)"], ["rw", "runAdd"], ["exact", "ret"]]),
        lemma("endings", params("x")+[["ok", "good(x)"], ["small", "x<8"]], "returns(x)", [
            ["have", "table",
             "allN(lambda y: implies((y==1)|(y==2)|(y==5)|(y==6),run(code,y,4)==y))",
             [["intro", "y", "hy"], *ending_cases([1, 2, 5])]],
            ["unfold_at", "ok", "good"], ["exact", "pair(0,table(x,auto))"]]),
    ])
    for letter in "VW":
        ls.append(lemma("lift"+letter, params("y")+[["ok", "good(y)"], ["ret", "returns(y)"]],
                        f"returns({letter}(y))", [
                            ["obtain", ["j", "hit"], "ret"], ["unfold", "returns"],
                            ["apply", "Exists.intro(j)"],
                            ["rw", "run"+letter+"(y,j,ok)",
                             "run"+letter+"(infer,4,And.left(stays(y,j,ok)))", "hit"]]))
    ls.extend([
        lemma("shorter", params("x t y m")+[
            ["ok", "good(y)"], ["hit", "run(code,x,t)==W(y)"], ["cap", "under(x,m)"]],
            "allN(lambda j: H(run(code,y,j))+3<=m)", [
                ["intro", "j"], ["have", "le", "cap(t+j)"],
                ["rw_at", "le", "runAdd", "hit", "runW(y,j,ok)", "HW(infer,And.left(stays(y,j,ok)))"],
                ["exact", "le"]]),
        lemma("shrink", [["waits", "wait"]]+params("a m")+[
            ["fewer", "allN(lambda i: implies(i<a,closed(i)))"],
            ["lower", "allN(lambda j: implies(j<m,inner(a,j)))"]], "inner(a,m)", [
                ["intro", "x", "ok", "cost", "cap"],
                ["obtain", ["t", "ev"], "waits(x,ok)"],
                ["obtain", ["now", "le"], "stays(x,t,ok)"],
                ["apply", "later(x,t)"],
                ["split", "ev", "caseOf", [["exact", "endings(infer,now,caseOf)"]], [
                    ["obtain", ["y", "pos", "block"], "caseOf"],
                    ["split", "block", "hit", [
                        ["rw_at", "le", "hit", "DV(y,pos)"], ["rw", "hit"],
                        ["exact", "liftV(y,pos,fewer(D(y),auto,y,pos,Nat.le_refl(D(y))))"]], [
                        ["have", "strict", "shorter(x,t,y,m,pos,hit,cap)"],
                        ["have", "room", "strict(0)"],
                        ["have", "short", "under(y,m-3)", [
                            ["intro", "j"], ["have", "v", "strict(j)"], ["omega"]]],
                        ["rw_at", "le", "hit", "DW(y,pos)"], ["rw", "hit"],
                        ["exact", "liftW(y,pos,lower(m-3,auto,y,pos,auto,short))"]]]]]]),
        lemma("close", [["waits", "wait"], ["bounded", "boundH"]]+params("a"), "closed(a)", [
            ["strong", "a", "i", "fewer", None, [
                ["have", "within", "allN(lambda m: inner(i,m))", [
                    ["intro", "m"], ["strong", "m", "j", "lower", None, [
                        ["exact", "shrink(waits,i,j,fewer,lower)"]]]]],
                ["intro", "x", "ok", "cost"],
                ["obtain", ["m", "cap"], "bounded(x,ok)"],
                ["exact", "within(m,x,ok,cost,cap)"]]]]),
        lemma("allFour", [["waits", "wait"], ["bounded", "boundH"]]+params("x"), "returns(x)", [
            ["obtain", ["t", "hit"], "entry(x)"], ["apply", "later(x,t)"],
            ["split", "hit", "caseOf", [
                ["rw", "caseOf"], ["have", "fixed", "run(code,0,4)==0", [["decide"]]],
                ["exact", "pair(0,fixed)"]], [
                ["exact", "close(waits,bounded,D(run(code,x,t)),infer,caseOf,Nat.le_refl(infer))"]]]]),
    ])
    p["assuming"] = "wait & boundH"
    p["proof"] = [
        ["intro", "premises"], ["obtain", ["waits", "bounded"], "premises"],
        ["constructor"], ["exact", "valid"], ["intro", "x"],
        ["obtain", ["t", "ret"], "allFour(waits,bounded,x)"],
        ["have", "hit", "run(code,x,t+4)==run(code,x,t)", [
            ["rw", "runAdd"], ["exact", "ret"]]],
        ["exact", "pair(t,t+4,auto,Eq.symm(hit))"]]


def ending_cases(rest):
    if not rest:
        return [eq("y==6"), ["rw", "eqn"], ["decide"]]
    val = rest[0]
    return [["cases", "at"+str(val), f"y=={val}", [["rw", "at"+str(val)], ["decide"]],
             ending_cases(rest[1:])]]
