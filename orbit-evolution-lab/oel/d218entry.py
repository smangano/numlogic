"""Hand translation of the entry argument in SmallMachine40338Phase.lean.

Use the original table's scanner states directly. The fold counts trailing
zeros plus one on positive inputs. Zero has its own code so the count is
total, including when the orbit falls into the fixed point.
"""

from .d217controls import definition, lemma


def add(p):
    """Append the scanner identities, two phases and all-input entry."""
    x = [["x", "Nat"]]
    y = [["y", "Nat"]]
    hit = "(run(code,x,n)==0)|good(run(code,x,n))"
    exists = f"someN(lambda n: {hit})"
    for q, head in enumerate("CAB"):
        p["defs"].append(definition(head, x, f"scan(code,{q},x)"))
    p["defs"].extend([
        definition("F", x, "tick(code,x)"),
        dict(name="good", params=x, type="Prop", value="(x%4==1)|(x%4==2)"),
        dict(name="entered", params=x, type="Prop", value=exists),
        definition("zStep", [["b", "Nat"], ["a", "Nat"]], "1+(1-b)*a"),
        definition("zCount", x, "fold(zStep,0,x)"),
    ])
    lemmas = p["lemmas"]

    # Derive the six rows from scan_step. In this table state zero is C,
    # whereas the closely related 13814 proof numbers C last.
    for b, arg, heads, output in ((0, "2*y", "CBC", (0, 0, 1)),
                                  (1, "2*y+1", "ACB", (1, 0, 1))):
        lemmas.append(lemma(f"entryLow{b}", y, f"low({arg})=={b}", [
            ["apply", "Fin.ext"], ["change", f"({arg})%2=={b}"], ["omega"]]))
        for q, head in enumerate("CAB"):
            target = heads[q]
            bit = output[q]
            rhs = ("1+" if bit else "") + f"2*{target}(y)"
            lemmas.append(lemma(head + str(b), y, f"{head}({arg})=={rhs}", [
                ["have", "hf", "Flushes(code)", [["exact", "valid"]]],
                ["have", "div", f"({arg})//2==y", [["omega"]]],
                ["have", "digit", f"out(code,{q},{b})=={bit}", [["decide"]]],
                ["have", "go", f"next(code,{q},{b})=={'CAB'.index(target)}", [["decide"]]],
                ["unfold", *dict.fromkeys((head, target))],
                ["rw", "scan_step(hf)", f"entryLow{b}", "div", "digit", "go",
                 *([] if bit else ["Nat.zero_add"])]]))
        lemmas.append(lemma(f"entryTick{b}", y, f"F({arg})=={'CA'[b]}(y)", [
            ["have", "hf", "Flushes(code)", [["exact", "valid"]]],
            ["have", "div", f"({arg})//2==y", [["omega"]]],
            ["have", "go", f"next(code,0,{b})=={b}", [["decide"]]],
            ["unfold", "F"], ["rw", "tick_step(hf)", f"entryLow{b}", "div", "go"],
            ["rfl"]]))

    for head, bit, name in (("A", 0, "evenA"), ("B", 1, "oddB")):
        lemmas.append(lemma(name, y, f"{head}(y)%2=={bit}", [
            ["cases", "even", "y%2==0",
             [["have", "eq", "y==2*(y//2)", [["omega"]]],
              ["rw", "eq", head+"0"], ["omega"]],
             [["have", "eq", "y==2*(y//2)+1", [["omega"]]],
              ["rw", "eq", head+"1"], ["omega"]]]]))

    lemmas.extend([
        lemma("F2", y, "F(4*y+2)==1+2*A(y)", [
            ["have", "eq", "4*y+2==2*(2*y+1)", [["omega"]]],
            ["rw", "eq", "entryTick0", "C1"]]),
        lemma("F1", y, "F(4*y+1)==2*B(y)", [
            ["have", "eq", "4*y+1==2*(2*y)+1", [["omega"]]],
            ["rw", "eq", "entryTick1", "A0"]]),
        lemma("runAdd", x + [["m", "Nat"], ["n", "Nat"]],
              "run(code,x,m+n)==run(code,run(code,x,m),n)", [
                  ["induct", "n", "k", "ih", [["rfl"]], [
                      ["change", "tick(code,run(code,x,m+k))==tick(code,run(code,run(code,x,m),k))"],
                      ["rw", "ih"]]]]),
        lemma("zZero", [], "zCount(0)==0", [["exact", "foldZero(zStep,0)"]]),
        lemma("zPos", x + [["pos", "x>0"]], "zCount(x)>0", [
            ["unfold", "zCount"], ["rw", "foldStep(zStep,0,x,pos)"],
            ["unfold", "zStep"], ["omega"]]),
        lemma("zEven", y + [["pos", "0<y"]], "zCount(2*y)==zCount(y)+1", [
            ["have", "lo", "(2*y)%2==0", [["omega"]]],
            ["have", "div", "(2*y)//2==y", [["omega"]]],
            ["unfold", "zCount"], ["rw", "foldStep(zStep,0,2*y,auto)", "lo", "div"],
            ["change", "1+1*zCount(y)==zCount(y)+1"], ["omega"]]),
        lemma("zOdd", y, "zCount(2*y+1)==1", [
            ["have", "lo", "(2*y+1)%2==1", [["omega"]]],
            ["have", "div", "(2*y+1)//2==y", [["omega"]]],
            ["unfold", "zCount"], ["rw", "foldStep(zStep,0,2*y+1,auto)", "lo", "div"],
            ["change", "1+0*zCount(y)==1"], ["omega"]]),
        lemma("zCopy", x, "zCount(C(x))==zCount(x)", [
            ["strong", "x", "u", "ih", None, [
                ["cases", "zero", "u==0",
                 [["have", "base", "C(0)==0", [["decide"]]], ["rw", "zero", "base"]],
                 [["cases", "even", "u%2==0", [
                     ["have", "tail", "ih(u//2,auto)"],
                     ["have", "pos", "zPos(u//2,auto)"],
                     ["have", "nonzero", "0<C(u//2)", [
                         ["cases", "z", "C(u//2)==0",
                          [["rw_at", "tail", "z", "zZero"], ["omega"]], [["omega"]]]]],
                     ["have", "eq", "u==2*(u//2)", [["omega"]]],
                     ["rw", "eq", "C0", "zEven(C(u//2),nonzero)", "zEven(u//2,auto)", "tail"]],
                    [["have", "eq", "u==2*(u//2)+1", [["omega"]]],
                     ["rw", "eq", "C1"],
                     ["have", "comm", "1+2*A(u//2)==2*A(u//2)+1", [["omega"]]],
                     ["rw", "comm", "zOdd", "zOdd"]]]]]]]]),
        lemma("entryNow", x + [["h", "(x==0)|good(x)"]], "entered(x)", [
            ["exact", "pair(0,h)"]]),
        lemma("entryLater", x + [["h", "entered(F(x))"]], "entered(x)", [
            ["obtain", ["s", "hs"], "h"],
            ["have", "eq", "run(code,x,1+s)==run(code,F(x),s)", [["exact", "runAdd(x,1,s)"]]],
            ["rw_at", "hs", "-eq"], ["exact", "pair(1+s,hs)"]]),
    ])

    # For a positive multiple of four the next term is even and loses
    # exactly one trailing zero. Stop when the residue reaches two.
    now = [["exact", "entryNow(u,Or.inl(zero))"]]
    lemmas.extend([
        lemma("entryEven", [["t", "Nat"]],
              "allN(lambda u: implies(u%2==0,implies(zCount(u)<=t,entered(u))))", [
                  ["induct", "t", "k", "ih",
                   [["intro", "u", "even", "bound"],
                    ["cases", "zero", "u==0", now,
                     [["have", "pos", "zPos(u,auto)"], ["omega"]]]],
                   [["intro", "u", "even", "bound"],
                    ["cases", "zero", "u==0", now, [
                        ["cases", "two", "u%4==2",
                         [["exact", "entryNow(u,Or.inr(Or.inr(two)))"]], [
                             ["have", "eq", "u==2*(u//2)", [["omega"]]],
                             ["have", "half", "u//2==2*(u//4)", [["omega"]]],
                             ["have", "go", "F(u)==C(u//2)", [
                                 ["have", "e", "entryTick0(u//2)"], ["rw_at", "e", "-eq"], ["exact", "e"]]],
                             ["have", "par", "F(u)%2==0", [["rw", "go", "half", "C0"], ["omega"]]],
                             ["have", "drop", "zEven(u//2,auto)"], ["rw_at", "drop", "-eq"],
                             ["have", "size", "zCount(F(u))<=k", [["rw", "go", "zCopy"], ["omega"]]],
                             ["exact", "entryLater(u,ih(F(u),par,size))"]]]]]]]]),
        lemma("entry", x, exists, [
            ["cases", "even", "x%2==0",
             [["exact", "entryEven(zCount(x),x,even,Nat.le_refl(zCount(x)))"]], [
                 ["have", "eq", "x==2*(x//2)+1", [["omega"]]],
                 ["have", "par", "F(x)%2==0", [["rw", "eq", "entryTick1", "evenA"]]],
                 ["exact", "entryLater(x,entryEven(zCount(F(x)),F(x),par,Nat.le_refl(zCount(F(x)))))"]]]]),
    ])
