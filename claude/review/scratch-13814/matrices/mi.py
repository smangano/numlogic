"""Search for a natural-number matrix interpretation of the 13814 remainder system.

Phi(L_i w $) = u_i M_w v with nonnegative integer entries.  Every rule must not raise Phi in any context;
a lock rule is 'strict' if it lowers Phi by at least 1 in every context.  Usage: mi.py D c [need] [timeout_s]
"""
import sys, time, json
from z3 import *
from srs import HEAD, END, TICK, TICK_EMPTY, LOCK

def search(D, c, locks, need=1, timeout=600, verbose=True):
    BW = 44
    cons = []
    def var(name):
        v = BitVec(name, BW); cons.append(ULE(v, c)); return v
    L = '01ABC'
    M = {x: [[var(f"M{x}_{r}_{k}") for k in range(D)] for r in range(D)] for x in L}
    U = [[var(f"u{i}_{k}") for k in range(D)] for i in range(6)]
    Vv = [var(f"v_{k}") for k in range(D)]
    pos = [Bool(f"pos_{k}") for k in range(D)]
    one = BitVecVal(1, BW)
    def mm(Aa, Bb): return [[sum((Aa[r][j] * Bb[j][k] for j in range(D)), BitVecVal(0, BW)) for k in range(D)] for r in range(D)]
    def rm(u, Aa): return [sum((u[j] * Aa[j][k] for j in range(D)), BitVecVal(0, BW)) for k in range(D)]
    def mv(Aa, v): return [sum((Aa[r][j] * v[j] for j in range(D)), BitVecVal(0, BW)) for r in range(D)]
    def dot(u, v): return sum((u[j] * v[j] for j in range(D)), BitVecVal(0, BW))
    for k in range(D):
        cons.append(Implies(pos[k], And(UGE(Vv[k], one), *[Or(*[And(UGE(M[x][k][k2], one), pos[k2]) for k2 in range(D)]) for x in L])))
    for l, r in HEAD:
        lhs = mm(M[l[0]], M[l[1]]); rhs = mm(M[r[0]], M[r[1]])
        cons += [UGE(lhs[a][b], rhs[a][b]) for a in range(D) for b in range(D)]
    for s, r in END:
        lhs = mv(M[s], Vv); rhs = Vv
        for ch in reversed(r): rhs = mv(M[ch], rhs)
        cons += [UGE(lhs[a], rhs[a]) for a in range(D)]
    for i, b, j, s in TICK:
        lhs = rm(U[i], M[b]); rhs = rm(U[j], M[s])
        cons += [UGE(lhs[a], rhs[a]) for a in range(D)]
    for i, j, s in TICK_EMPTY:
        cons.append(UGE(dot(U[i], Vv), dot(rm(U[j], M[s]), Vv)))
    strict = {}
    for (i, w, j, lab) in locks:
        lhs = U[i]
        for ch in w: lhs = rm(lhs, M[ch])
        cons += [UGE(lhs[a], U[j][a]) for a in range(D)]
        strict[(i, lab)] = Or(*[And(pos[a], UGE(lhs[a], U[j][a] + one)) for a in range(D)])
    s = Solver(); s.set("timeout", int(timeout * 1000))
    s.add(*cons)
    s.add(PbGe([(strict[k], 1) for k in strict], need))
    t0 = time.time(); res = s.check(); dt = time.time() - t0
    if verbose: print(f"D={D} c={c} locks={len(locks)} need={need}: {res} ({dt:.1f}s)", flush=True)
    if res != sat: return str(res), None
    m = s.model()
    def val(e): return m.eval(e, model_completion=True).as_long()
    sol = {"D": D, "M": {x: [[val(M[x][r][k]) for k in range(D)] for r in range(D)] for x in L},
           "u": [[val(U[i][k]) for k in range(D)] for i in range(6)], "v": [val(Vv[k]) for k in range(D)],
           "pos": [bool(m.eval(pos[k], model_completion=True)) for k in range(D)],
           "strict": [list(k) for k in strict if is_true(m.eval(strict[k], model_completion=True))]}
    return "sat", sol

if __name__ == "__main__":
    D = int(sys.argv[1]); c = int(sys.argv[2]); need = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    timeout = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    res, sol = search(D, c, LOCK, need, timeout)
    if sol: print(json.dumps(sol))
