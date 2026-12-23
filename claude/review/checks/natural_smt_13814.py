"""Leaner search for a natural-number matrix interpretation of the 13814 remainder system.

All rules weakly decreasing, some lock rules strictly; every expression carries its own upper bound so bit-vectors stay narrow.
Needs z3 (pip install z3-solver).
Usage (from the repository root): python3 claude/review/checks/natural_smt_13814.py D c [need] [timeout_s] [locks: all|V|W]
"""
import sys, time, json
sys.path.insert(0, "claude/review/checks")
from z3 import *
from srs_13814 import HEAD, END, TICK, TICK_EMPTY, LOCK

class E:
    __slots__ = ("bv", "ub")
    def __init__(self, bv, ub): self.bv, self.ub = bv, ub
def width(ub): return max(1, ub.bit_length())
def ext(e, w): return ZeroExt(w - e.bv.size(), e.bv) if w > e.bv.size() else e.bv
def const(n): return E(BitVecVal(n, width(n)), n)
def add(a, b):
    ub = a.ub + b.ub; w = width(ub); return E(ext(a, w) + ext(b, w), ub)
def mul(a, b):
    ub = a.ub * b.ub; w = width(ub); return E(ext(a, w) * ext(b, w), ub)
def total(xs):
    xs = list(xs)
    while len(xs) > 1:
        xs = [add(xs[k], xs[k+1]) if k + 1 < len(xs) else xs[k] for k in range(0, len(xs), 2)]
    return xs[0]
def ge(a, b):
    w = max(a.bv.size(), b.bv.size()); return UGE(ext(a, w), ext(b, w))

def search(D, c, locks, need=1, timeout=600, verbose=True, extra=None):
    cons = []
    wb = width(c)
    def var(name):
        v = BitVec(name, wb)
        if c != (1 << wb) - 1: cons.append(ULE(v, c))
        return E(v, c)
    L = '01ABC'
    M = {x: [[var(f"M{x}_{r}_{k}") for k in range(D)] for r in range(D)] for x in L}
    U = [[var(f"u{i}_{k}") for k in range(D)] for i in range(6)]
    Vv = [var(f"v_{k}") for k in range(D)]
    pos = [Bool(f"pos_{k}") for k in range(D)]
    one = const(1)
    def mm(Aa, Bb): return [[total(mul(Aa[r][j], Bb[j][k]) for j in range(D)) for k in range(D)] for r in range(D)]
    def rm(u, Aa): return [total(mul(u[j], Aa[j][k]) for j in range(D)) for k in range(D)]
    def mv(Aa, v): return [total(mul(Aa[r][j], v[j]) for j in range(D)) for r in range(D)]
    def dot(u, v): return total(mul(u[j], v[j]) for j in range(D))
    for k in range(D):
        cons.append(Implies(pos[k], And(ge(Vv[k], one), *[Or(*[And(ge(M[x][k][k2], one), pos[k2]) for k2 in range(D)]) for x in L])))
    for l, r in HEAD:
        lhs = mm(M[l[0]], M[l[1]]); rhs = mm(M[r[0]], M[r[1]])
        cons += [ge(lhs[a][b], rhs[a][b]) for a in range(D) for b in range(D)]
    for s, r in END:
        lhs = mv(M[s], Vv); rhs = Vv
        for ch in reversed(r): rhs = mv(M[ch], rhs)
        cons += [ge(lhs[a], rhs[a]) for a in range(D)]
    for i, b, j, s in TICK:
        lhs = rm(U[i], M[b]); rhs = rm(U[j], M[s])
        cons += [ge(lhs[a], rhs[a]) for a in range(D)]
    for i, j, s in TICK_EMPTY:
        cons.append(ge(dot(U[i], Vv), dot(rm(U[j], M[s]), Vv)))
    strict = {}
    for (i, w, j, lab) in locks:
        lhs = U[i]
        for ch in w: lhs = rm(lhs, M[ch])
        cons += [ge(lhs[a], U[j][a]) for a in range(D)]
        strict[(i, lab)] = Or(*[And(pos[a], ge(lhs[a], add(U[j][a], one))) for a in range(D)])
    s = Solver(); s.set("timeout", int(timeout * 1000))
    s.add(*cons)
    s.add(PbGe([(strict[k], 1) for k in strict], need))
    if extra: s.add(*extra(M, U, Vv))
    t0 = time.time(); res = s.check(); dt = time.time() - t0
    if verbose: print(f"D={D} c={c} locks={len(locks)} need={need}: {res} ({dt:.1f}s)", flush=True)
    if res != sat: return str(res), None
    m = s.model()
    def val(e): return m.eval(e.bv, model_completion=True).as_long()
    sol = {"D": D, "M": {x: [[val(M[x][r][k]) for k in range(D)] for r in range(D)] for x in L},
           "u": [[val(U[i][k]) for k in range(D)] for i in range(6)], "v": [val(Vv[k]) for k in range(D)],
           "pos": [bool(m.eval(pos[k], model_completion=True)) for k in range(D)],
           "strict": [list(k) for k in strict if is_true(m.eval(strict[k], model_completion=True))]}
    return "sat", sol

if __name__ == "__main__":
    D = int(sys.argv[1]); c = int(sys.argv[2]); need = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    timeout = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    which = sys.argv[5] if len(sys.argv) > 5 else "all"
    locks = [l for l in LOCK if which == "all" or l[3] == which]
    res, sol = search(D, c, locks, need, timeout)
    if sol: print(json.dumps(sol))
