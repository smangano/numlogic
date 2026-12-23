"""The first search that worked on 13814: a max-plus (arctic) matrix interpretation of the remainder system, by z3.

This is the script that produced arctic_cert_13814.json on 2026-12-23 (run: D = 3, c = 1, all twelve lock rules
listed, at least one strict).  z3 returned a model in which all six V rules are strict.  The faster python-sat
version, arctic_sat_13814.py, was written afterwards and returns other models.

Entries are -inf or 0..c.  Phi(L_i w $) = max-plus product u_i M_w v, kept finite through index 0.
Every rule must not raise Phi; a lock rule is strict if every entry drops (or is -inf on both sides).
Lock rules that are not listed are left unconstrained.
Needs z3 (pip install z3-solver).
Usage (from the repository root): python3 claude/review/checks/arctic_z3_13814.py D c [need] [timeout_s] [all|V|W]
"""
import sys, time, json
sys.path.insert(0, "claude/review/checks")
from z3 import *
from srs_13814 import HEAD, END, TICK, TICK_EMPTY, LOCK

class A:
    __slots__ = ("fin", "bv", "ub")
    def __init__(self, fin, bv, ub): self.fin, self.bv, self.ub = fin, bv, ub
def width(ub): return max(1, ub.bit_length())
def ext(bv, w): return ZeroExt(w - bv.size(), bv) if w > bv.size() else bv
def plus(a, b):
    ub = a.ub + b.ub; w = width(ub); return A(And(a.fin, b.fin), ext(a.bv, w) + ext(b.bv, w), ub)
def amax(a, b):
    ub = max(a.ub, b.ub); w = width(ub); x, y = ext(a.bv, w), ext(b.bv, w)
    return A(Or(a.fin, b.fin), If(And(a.fin, b.fin), If(UGE(x, y), x, y), If(a.fin, x, y)), ub)
def amax_all(xs):
    xs = list(xs)
    while len(xs) > 1:
        xs = [amax(xs[k], xs[k+1]) if k + 1 < len(xs) else xs[k] for k in range(0, len(xs), 2)]
    return xs[0]
def ge(a, b):
    w = max(a.bv.size(), b.bv.size()); return Or(Not(b.fin), And(a.fin, UGE(ext(a.bv, w), ext(b.bv, w))))
def gt(a, b):
    w = max(a.bv.size(), b.bv.size()); return Or(Not(b.fin), And(a.fin, UGT(ext(a.bv, w), ext(b.bv, w))))

def search(D, c, locks, need=1, timeout=600, verbose=True):
    cons = []; wb = width(c)
    def var(name):
        v = BitVec(name, wb); f = Bool(name + "_f")
        if c != (1 << wb) - 1: cons.append(ULE(v, c))
        return A(f, v, c)
    L = '01ABC'
    M = {x: [[var(f"M{x}_{r}_{k}") for k in range(D)] for r in range(D)] for x in L}
    U = [[var(f"u{i}_{k}") for k in range(D)] for i in range(6)]
    Vv = [var(f"v_{k}") for k in range(D)]
    for x in L: cons.append(M[x][0][0].fin)
    for i in range(6): cons.append(U[i][0].fin)
    cons.append(Vv[0].fin)
    def mm(Aa, Bb): return [[amax_all(plus(Aa[r][j], Bb[j][k]) for j in range(D)) for k in range(D)] for r in range(D)]
    def rm(u, Aa): return [amax_all(plus(u[j], Aa[j][k]) for j in range(D)) for k in range(D)]
    def mv(Aa, v): return [amax_all(plus(Aa[r][j], v[j]) for j in range(D)) for r in range(D)]
    def dot(u, v): return amax_all(plus(u[j], v[j]) for j in range(D))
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
        strict[(i, lab)] = And(*[gt(lhs[a], U[j][a]) for a in range(D)])
    s = Solver(); s.set("timeout", int(timeout * 1000))
    s.add(*cons)
    s.add(PbGe([(strict[k], 1) for k in strict], need))
    t0 = time.time(); res = s.check(); dt = time.time() - t0
    if verbose: print(f"arctic D={D} c={c} locks={len(locks)} need={need}: {res} ({dt:.1f}s)", flush=True)
    if res != sat: return str(res), None
    m = s.model()
    def val(e):
        return m.eval(e.bv, model_completion=True).as_long() if is_true(m.eval(e.fin, model_completion=True)) else None
    sol = {"D": D, "M": {x: [[val(M[x][r][k]) for k in range(D)] for r in range(D)] for x in L},
           "u": [[val(U[i][k]) for k in range(D)] for i in range(6)], "v": [val(Vv[k]) for k in range(D)],
           "strict": [list(k) for k in strict if is_true(m.eval(strict[k], model_completion=True))]}
    return "sat", sol

if __name__ == "__main__":
    D = int(sys.argv[1]); c = int(sys.argv[2]); need = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    timeout = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    which = sys.argv[5] if len(sys.argv) > 5 else "all"
    locks = [l for l in LOCK if which == "all" or l[3] == which]
    res, sol = search(D, c, locks, need, timeout)
    if sol: print(json.dumps(sol))
