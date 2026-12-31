"""An independent proposer's test of the D2.17 language: 29132 cycles, by a proof the compiler's
author did not write for it (the argument of notes/29132-shut-door.md, transferable-proofs thread).
Only the data below is new. The one change to the lab is that this script admits the public, solved
table 29132 to the panel. Run from orbit-evolution-lab:
python3 -B -S ../claude/review/checks/oel-d217/shut29132.py [--write FILE]"""
import json, sys, time
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d216, d216lean, d217
CODE = 29132
ROWS = [[CODE // 6**i % 6 // 2, CODE // 6**i % 6 % 2] for i in range(6)]
def lem(name, params, ty, *proof): return dict(name=name, params=params, type=ty, proof=list(proof))
hf = ["have", "hf", "Flushes(code)", [["exact", "valid"]]]
def step(q, b, nxt, out, rhs):
    return lem(f"s{q}{b}", [["x", "Nat"], ["h", f"low(x) == {b}"]], f"scan(code,{q},x) == {rhs}", hf,
               ["have", "n", f"next(code,{q},{b}) == {nxt}", [["decide"]]],
               ["have", "o", f"out(code,{q},{b}) == {out}", [["decide"]]],
               ["rw", "scan_step(hf)", "h", "n", "o"], *([] if out else [["omega"]]))
def split(x, even, odd, tag=""):
    """Branch on the low digit of x, giving equations for low(x) and for x%2."""
    return ["cases", "h", f"low({x}) == 0",
            [["have", "r"+tag, f"{x}%2 == 0", [["exact", "congrArg(Fin.val,h)"]]], *even],
            [["have", "h1", f"low({x}) == 1", [["exact", f"other(low({x}),h)"]]],
             ["have", "r"+tag, f"{x}%2 == 1", [["exact", "congrArg(Fin.val,h1)"]]], *odd]]
P = dict(kind="proof",
 defs=[dict(name="M", params=[["d", "Nat"]], type="Nat", value="2**d-1")],
 lemmas=[
  lem("other", [["b", "Bit"], ["h", "b != 0"]], "b == 1",
      ["have", "all", "allBit(lambda c: implies(c != 0, c == 1))", [["decide"]]], ["exact", "all(b,h)"]),
  lem("pos", [["d", "Nat"]], "0 < 2**d",
      ["induct", "d", "k", "ih", [["decide"]], [["rw", "Nat.pow_succ"], ["omega"]]]),
  lem("small", [["d", "Nat"]], "d < 2**d",
      ["induct", "d", "k", "ih", [["decide"]], [["rw", "Nat.pow_succ"], ["omega"]]]),
  lem("mzero", [], "M(0) == 0", ["rfl"]) ,
  lem("msucc", [["d", "Nat"]], "M(d+1) == 1+2*M(d)",
      ["have", "p", "pos(d)"], ["unfold", "M"], ["rw", "Nat.pow_succ"], ["omega"]),
  step(0,0,1,0,"2*scan(code,1,x//2)"), step(0,1,0,1,"1+2*scan(code,0,x//2)"),
  step(1,0,2,1,"1+2*scan(code,2,x//2)"), step(1,1,1,0,"2*scan(code,1,x//2)"),
  step(2,0,2,0,"2*scan(code,2,x//2)"), step(2,1,1,1,"1+2*scan(code,1,x//2)"),
  lem("z0", [], "scan(code,0,0) == 2", ["rw", "scan_zero"], ["decide"]),
  lem("z1", [], "scan(code,1,0) == 1", ["rw", "scan_zero"], ["decide"]),
  lem("z2", [], "scan(code,2,0) == 0", ["rw", "scan_zero"], ["decide"]),
  # State 1 never writes zero.
  lem("onepos", [["x", "Nat"]], "scan(code,1,x) != 0",
      ["strong", "x", "x1", "ih", None, [["cases", "z", "x1 == 0",
        [["rw", "z", "z1"], ["decide"]],
        [["have", "i", "ih(x1//2,auto)"], split("x1", [["rw", "s10(x1,h)"], ["omega"]],
                                                       [["rw", "s11(x1,h1)"], ["omega"]])]]]]),
  # State 0 never writes a solid block of ones.
  lem("zeronot", [["x", "Nat"]], "allN(lambda d: scan(code,0,x) != M(d))",
      ["strong", "x", "x1", "ih", None, [["intro", "d"], ["have", "m0", "mzero"], ["cases", "z", "x1 == 0",
        [["rw", "z", "z0"], ["induct", "d", "k", "u", [["omega"]], [["rw", "msucc"], ["omega"]]]],
        [["have", "q", "onepos(x1//2)"], ["induct", "d", "k", "u",
          [split("x1", [["rw", "s00(x1,h)"], ["omega"]], [["rw", "s01(x1,h1)"], ["omega"]])],
          [["have", "i", "ih(x1//2,auto,k)"], ["rw", "msucc"],
           split("x1", [["rw", "s00(x1,h)"], ["omega"]], [["rw", "s01(x1,h1)"], ["omega"]])]]]]]]),
  # Writing d ones from states 1 and 2 fixes the parity of d.
  lem("block", [["x", "Nat"]],
      "allN(lambda d: implies(scan(code,1,x) == M(d), d%2 == 1) & implies(scan(code,2,x) == M(d), d%2 == 0))",
      ["strong", "x", "x1", "ih", None, [["intro", "d"], ["have", "m0", "mzero"], ["have", "q", "onepos(x1)"],
       ["induct", "d", "k", "u", [["rw", "m0"], ["omega"]], [["rw", "msucc"], ["cases", "z", "x1 == 0",
        [["rw", "z", "z1", "z2"], ["induct", "k", "l", "v", [["omega"]], [["rw", "msucc"], ["omega"]]]],
        [["have", "i", "ih(x1//2,auto,k)"],
         split("x1", [["rw", "s10(x1,h)", "s20(x1,h)"], ["omega"]],
                     [["rw", "s11(x1,h1)", "s21(x1,h1)"], ["omega"]])]]]]]]),
  # The shut door: 2^d - 1 with d even has no predecessor.
  lem("door", [["x", "Nat"], ["d", "Nat"], ["e", "tick(code,x) == M(d)"]], "d%2 == 1", hf,
      ["rw_at", "e", "tick_step(hf)"],
      split("x", [["have", "n", "next(code,0,0) == 1", [["decide"]]], ["rw_at", "e", "h", "n"],
                  ["exact", "And.left(block(x//2,d))(e)"]],
                 [["have", "n", "next(code,0,1) == 0", [["decide"]]], ["rw_at", "e", "h1", "n"],
                  ["have", "c", "zeronot(x//2,d)"], ["omega"]])),
  lem("body", [["k", "Nat"]], "allN(lambda x: implies(x < 2**k, (scan(code,1,x) < 2**(k+1)) & (scan(code,2,x) < 2**(k+1))))",
      ["induct", "k", "j", "ih",
        [["intro", "x", "hx"], ["have", "z", "x == 0", [["rw_at", "hx", "Nat.pow_zero"], ["omega"]]],
         ["rw", "z", "z1", "z2"], ["decide"]],
        [["intro", "x", "hx"], ["rw_at", "hx", "Nat.pow_succ"], ["have", "i", "ih(x//2,auto)"],
         ["have", "p", "2**(j+1+1) == 2**(j+1)*2", [["exact", "Nat.pow_succ(2,j+1)"]]], ["rw", "p"],
         split("x", [["rw", "s10(x,h)", "s20(x,h)"], ["omega"]], [["rw", "s11(x,h1)", "s21(x,h1)"], ["omega"]], "e")]]),
  lem("head", [["k", "Nat"]], "allN(lambda x: implies(x < M(k), scan(code,0,x) < 2**(k+1)))",
      ["induct", "k", "j", "ih",
        [["intro", "x", "hx"], ["have", "m0", "mzero"], ["omega"]],
        [["intro", "x", "hx"], ["rw_at", "hx", "msucc"], ["have", "p", "2**(j+1+1) == 2**(j+1)*2", [["exact", "Nat.pow_succ(2,j+1)"]]],
         ["have", "pp", "pos(j)"], ["have", "mj", "M(j) == 2**j-1", [["rfl"]]], ["rw", "p"],
         split("x", [["have", "i", "And.left(body(j,x//2,auto))"], ["rw", "s00(x,h)"], ["omega"]],
                    [["have", "i", "ih(x//2,auto)"], ["rw", "s01(x,h1)"], ["omega"]], "e")]]),
  # Below 2^d only the solid block can leave the d-bit range.
  lem("exit", [["d", "Nat"], ["x", "Nat"]], "implies(x < M(d), tick(code,x) < 2**d)",
      ["induct", "d", "j", "u",
        [["intro", "hx"], ["have", "m0", "mzero"], ["omega"]],
        [["intro", "hx"], hf, ["rw_at", "hx", "msucc"], ["have", "pp", "pos(j)"], ["have", "mj", "M(j) == 2**j-1", [["rfl"]]],
         ["rw", "tick_step(hf)"],
         split("x", [["have", "n", "next(code,0,0) == 1", [["decide"]]], ["rw", "h", "n"], ["exact", "And.left(body(j,x//2,auto))"]],
                    [["have", "n", "next(code,0,1) == 0", [["decide"]]], ["rw", "h1", "n"], ["exact", "head(j,x//2,auto)"]], "e")]]),
  # So an even width range without its solid block is closed.
  lem("stays", [["k", "Nat"], ["x", "Nat"], ["h", "x < M(2*k)"]], "allN(lambda t: run(code,x,t) < M(2*k))",
      ["intro", "t"], ["induct", "t", "s", "ih", [["exact", "h"]],
        [["change", "tick(code,run(code,x,s)) < M(2*k)"], ["have", "a", "exit(2*k,run(code,x,s),ih)"],
         ["have", "ne", "tick(code,run(code,x,s)) != M(2*k)", [["intro", "e"], ["have", "o", "door(run(code,x,s),2*k,e)"], ["omega"]]],
         ["have", "mk", "M(2*k) == 2**(2*k)-1", [["rfl"]]], ["omega"]]]),
  lem("bounded", [["x", "Nat"]], "allN(lambda t: run(code,x,t) <= M(2*(x+1)))",
      ["intro", "t"], ["have", "a", "small(x+1)"], ["have", "b", "2**(x+1) <= 2**(2*(x+1))", [["exact", "Nat.pow_le_pow_right(auto,auto)"]]],
      ["have", "mk", "M(2*(x+1)) == 2**(2*(x+1))-1", [["rfl"]]],
      ["exact", "Nat.le_of_lt(stays(x+1,x,auto,t))"]),
 ], proof=[["exact", "pair(valid,funN(lambda x: repeat_of_bounded(pair(M(2*(x+1)),bounded(x)))))"]])
def run(P):
    d216.PRACTICE = d216.PRACTICE | {CODE}
    t = dict(rows=ROWS, goal="cycles"); assert d216lean.number(ROWS) == CODE
    s = time.time(); r = d217._check(t, P); return r, time.time() - s
if __name__ == "__main__":
    r, s = run(P); print(r["status"], f"{s:.0f}s", r["reason"][:1500])
