"""SAT search for a max-plus certificate that W locks are finite on the defect-free system (see lodd_13814.py).

Usage (from the repository root): python3 claude/review/checks/arctic_sat_lodd_13814.py D c need [exclude]     exclude = comma list of lock phases already removed, e.g. 1,3
"""
import sys, time, json
sys.path.insert(0, "claude/review/checks")
from pysat.solvers import Cadical153
from arctic_sat_13814 import Enc, Q as Qn, entry, combine, geq
QI = (0, 1, 0, 1, 1, 1)
LOCKS = {1: [1, 1], 3: [1, 0], 5: [0, 1], 0: [0, 0, 1], 2: [0, 1, 0], 4: [0, 1, 1]}
SHORT = [(0, [0, 0], 'e', 3), (4, [0, 1], 'e', 1), (2, [0, 1], 'o', 5)]

def build(D, c, active):
    enc = Enc(); R = range(D)
    T = [[[entry(enc, c) for _ in R] for _ in R] for z in range(2)]
    H = [[[entry(enc, c) for _ in R] for _ in R] for s in range(2)]
    U = [[entry(enc, c) for _ in R] for i in range(6)]
    Vr = {t: [entry(enc, c) for _ in R] for t in 'eon'}
    for m in T + H: enc.add([m[0][0].ge[0]])
    for i in range(6): enc.add([U[i][0].ge[0]])
    for t in 'eon': enc.add([Vr[t][0].ge[0]])
    def mm(Aa, Bb, lower): return [[combine(enc, [(Aa[r][j], Bb[j][q]) for j in R], lower) for q in R] for r in R]
    def rm(u, Aa, lower): return [combine(enc, [(u[j], Aa[j][q]) for j in R], lower) for q in R]
    def mv(Aa, v, lower): return [combine(enc, [(Aa[r][j], v[j]) for j in R], lower) for r in R]
    def dot(u, v, lower): return combine(enc, [(u[j], v[j]) for j in R], lower)
    def matge(lhs, rhs):
        for a in R:
            for b in R: geq(enc, lhs[a][b], rhs[a][b])
    def vecge(lhs, rhs):
        for a in R: geq(enc, lhs[a], rhs[a])
    # head rules  s z -> z' s'   with z' = 1 - s, s' = s + z
    for s in range(2):
        for z in range(2):
            matge(mm(H[s], T[z], True), mm(T[1 - s], H[(s + z) % 2], False))
    # top rules
    vecge(mv(H[0], Vr['e'], True), mv(T[1], Vr['e'], False))
    vecge(mv(H[1], Vr['e'], True), Vr['o'])
    vecge(mv(H[0], Vr['o'], True), Vr['e'])
    vecge(mv(H[1], Vr['o'], True), mv(T[0], Vr['e'], False))
    # ticks
    for i in range(6):
        j = (i + 1) % 6
        if i % 2:
            vecge(U[i], rm(U[j], H[1], False))
            geq(enc, dot(U[i], Vr['n'], True), dot(U[j], Vr['e'], False))
        else:
            for z in range(2):
                vecge(rm(U[i], T[z], True), rm(U[j], H[(QI[i] + z) % 2], False))
            if QI[i] == 0:
                geq(enc, dot(U[i], Vr['e'], True), dot(U[j], Vr['e'], False))
                geq(enc, dot(U[i], Vr['o'], True), dot(U[j], Vr['n'], False))
            else:
                geq(enc, dot(U[i], Vr['e'], True), dot(U[j], Vr['n'], False))
                geq(enc, dot(U[i], Vr['o'], True), dot(U[j], Vr['e'], False))
    S = {}
    for i in active:
        lhs = U[i]
        for z in LOCKS[i]: lhs = rm(lhs, T[z], True)
        j = (i + 3) % 6
        sv = enc.new(); S[i] = sv
        for a in R:
            geq(enc, lhs[a], U[j][a]); geq(enc, lhs[a], U[j][a], guard=sv, strict=True)
    for (i, zs, t, j) in SHORT:
        if i not in active: continue
        lhs = U[i]
        for z in zs: lhs = rm(lhs, T[z], True)
        geq(enc, dot(lhs, Vr[t], True), dot(U[j], Vr['n'], False))
    return enc, T, H, U, Vr, S

def solve(D, c, active, need=1, verbose=True):
    enc, T, H, U, Vr, S = build(D, c, active)
    sol = Cadical153(bootstrap_with=enc.cl)
    lits = [S[i] for i in active]
    if need == 1: sol.add_clause(lits)
    else:
        from pysat.card import CardEnc
        for cl in CardEnc.atleast(lits=lits, bound=need, top_id=enc.n).clauses: sol.add_clause(cl)
    t0 = time.time(); ok = sol.solve(); dt = time.time() - t0
    if verbose: print(f"lodd D={D} c={c} active={active} need={need}: {'sat' if ok else 'unsat'} ({dt:.1f}s, {enc.n} vars)", flush=True)
    if not ok: return None
    model = set(l for l in sol.get_model() if l > 0)
    def val(q):
        v = None
        for t, l in enumerate(q.ge):
            if l in model: v = t
            else: break
        return v
    R = range(D)
    return {"D": D, "T": [[[val(T[z][r][q]) for q in R] for r in R] for z in range(2)],
            "H": [[[val(H[s][r][q]) for q in R] for r in R] for s in range(2)],
            "u": [[val(U[i][q]) for q in R] for i in range(6)], "v": {t: [val(Vr[t][q]) for q in R] for t in 'eon'},
            "active": active, "strict": [i for i in active if S[i] in model]}

if __name__ == "__main__":
    D = int(sys.argv[1]); c = int(sys.argv[2]); need = int(sys.argv[3])
    excl = {int(x) for x in sys.argv[4].split(",")} if len(sys.argv) > 4 and sys.argv[4] else set()
    active = [i for i in range(6) if i not in excl]
    sol = solve(D, c, active, need)
    if sol: print(json.dumps(sol))
