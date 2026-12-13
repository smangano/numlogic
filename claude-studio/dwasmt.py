"""Copy-register (DWA) certificate search with unbounded real weights, via Z3 (lazy linear arithmetic).
Usage: dwasmt.py SYSTEM n mode [seconds]"""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dwa import SYSTEMS, SWAPS, LEAD, verify
from z3 import *

def build(system, n, mode, symmetry=True):
    rules = SYSTEMS[system]; S = n
    s = Solver()
    T = {x: [[Bool(f"T{x}_{j}_{m}") for m in range(n+1)] for j in range(n)] for x in "abefg"}
    W = {x: [Real(f"w{x}_{j}") for j in range(n)] for x in "abefg"}
    kap = [Real(f"k{j}") for j in range(n)]
    for x in "abefg":
        for j in range(n):
            s.add(PbEq([(b, 1) for b in T[x][j]], 1)); s.add(W[x][j] >= 0)
    for j in range(n): s.add(kap[j] >= 0)
    markers = sorted({r[1] for r in rules} | {r[3] for r in rules})
    St = {}
    for i, mk in enumerate(markers):
        St[mk] = [Bool(f"S{mk}_{j}") for j in range(n)]
        s.add(PbEq([(b, 1) for b in St[mk]], 1))
    s.add(St[markers[0]][0])
    if symmetry:
        for j in range(1, n):
            s.add(Or([T[x][i][j] for x in "abefg" for i in range(j)] + [St[mk][j] for mk in markers[1:]]))
    cache = {}; cnt = [0]
    def table(word, withk):
        key = (word, withk)
        if key in cache: return cache[key]
        if word == "":
            End = [[BoolVal(m == j) for m in range(n+1)] for j in range(n+1)]
            Sum = [(kap[j] if withk else RealVal(0)) for j in range(n)] + [RealVal(0)]
        else:
            x, rest = word[-1], word[:-1]
            pEnd, pSum = table(rest, withk)
            End, Sum = [], []
            for j in range(n):
                cnt[0] += 1
                e = [Bool(f"E{cnt[0]}_{m}") for m in range(n+1)]
                v = Real(f"V{cnt[0]}")
                for m in range(n+1):
                    s.add(Implies(T[x][j][m], v == W[x][j] + pSum[m]))
                    for q in range(n+1):
                        if not is_false(pEnd[m][q]):
                            s.add(Implies(And(T[x][j][m], pEnd[m][q]), e[q]))
                End.append(e); Sum.append(v)
            End.append([BoolVal(m == n) for m in range(n+1)]); Sum.append(RealVal(0))
        cache[key] = (End, Sum); return cache[key]
    def same(cond, El, Er):
        for a in range(n+1):
            for b in range(n):
                if a != b: s.add(Implies(cond, Not(And(El[a], Er[b]))))
    for l, r in SWAPS:
        El, Sl = table(l, False); Er, Sr = table(r, False)
        for j in range(n):
            same(BoolVal(True), El[j], Er[j]); s.add(Sl[j] >= Sr[j])
    for l, r in LEAD:
        _, Sl = table(l, True); _, Sr = table(r, True)
        for j in range(n): s.add(Sl[j] >= Sr[j])
    stricts = []
    for i, (l, ml, r, mr) in enumerate(rules):
        b = Bool(f"strict{i}"); stricts.append(b)
        El, Sl = table(l, False); Er, Sr = table(r, False)
        for j in range(n):
            for j2 in range(n):
                if ml == mr and j != j2: continue
                c = And(St[ml][j], St[mr][j2])
                same(c, El[j], Er[j2])
                s.add(Implies(c, Sl[j] >= Sr[j2] + If(b, 1, 0)))
    if mode == "all": s.add(And(stricts))
    elif mode == "any": s.add(Or(stricts))
    else: s.add(stricts[int(mode)])
    return s, dict(T=T, W=W, kap=kap, St=St, stricts=stricts, markers=markers)

def solve(system, n, mode, seconds=600):
    s, v = build(system, n, mode)
    s.set("timeout", int(seconds*1000))
    t0 = time.time(); r = s.check(); sol = None
    if r == sat:
        from fractions import Fraction
        from math import lcm
        m = s.model()
        fr = lambda e: Fraction(m.eval(e, model_completion=True).as_fraction())
        allw = [fr(v["W"][x][j]) for x in "abefg" for j in range(n)] + [fr(k) for k in v["kap"]]
        L = lcm(*[f.denominator for f in allw])
        sol = dict(n=n,
            t={x: [next(q for q in range(n+1) if is_true(m.eval(v["T"][x][j][q], model_completion=True))) for j in range(n)] for x in "abefg"},
            w={x: [int(fr(v["W"][x][j])*L) for j in range(n)] for x in "abefg"},
            kap=[int(fr(k)*L) for k in v["kap"]],
            start={mk: next(j for j in range(n) if is_true(m.eval(v["St"][mk][j], model_completion=True))) for mk in v["markers"]},
            strict=[int(is_true(m.eval(b, model_completion=True))) for b in v["stricts"]])
        verify(system, sol)
    return str(r), time.time()-t0, sol

if __name__ == "__main__":
    a = sys.argv[1:]
    r, dt, sol = solve(a[0], int(a[1]), a[2], float(a[3]) if len(a) > 3 else 600)
    print(json.dumps(dict(system=a[0], n=int(a[1]), mode=a[2], status=r, seconds=round(dt, 1), sol=sol)), flush=True)
