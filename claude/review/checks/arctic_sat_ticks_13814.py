"""SAT search for a max-plus matrix interpretation of the 13814 remainder system with weights that may depend on the tick count mod k.

Phi(i, tau, u) = U[i][tau] (x) T[b_0][tau] (x) ... (x) T[b_n][tau] (x) v[tau]   (max-plus), tau = ticks so far mod k.
A head launched at a tick with label tau rewrites the tape from label tau to tau+1 as it passes.
Usage (from the repository root): python3 claude/review/checks/arctic_sat_ticks_13814.py D c k need locks [seed]     locks: W, V, all, or e.g. W0,W2
"""
import sys, time, json
sys.path.insert(0, "claude/review/checks")
from pysat.solvers import Cadical153
from srs_13814 import HEAD, END, TICK, TICK_EMPTY, LOCK
from arctic_sat_13814 import Enc, Q, entry, combine, geq, pick

def build(D, c, k, locks):
    enc = Enc(); R = range(D)
    T = {b: [[[entry(enc, c) for _ in R] for _ in R] for _ in range(k)] for b in '01'}
    H = {s: [[[entry(enc, c) for _ in R] for _ in R] for _ in range(k)] for s in 'ABC'}
    U = [[[entry(enc, c) for _ in R] for _ in range(k)] for i in range(6)]
    Vv = [[entry(enc, c) for _ in R] for _ in range(k)]
    for t in range(k):
        for b in '01': enc.add([T[b][t][0][0].ge[0]])
        for s in 'ABC': enc.add([H[s][t][0][0].ge[0]])
        for i in range(6): enc.add([U[i][t][0].ge[0]])
        enc.add([Vv[t][0].ge[0]])
    def mm(Aa, Bb, lower): return [[combine(enc, [(Aa[r][j], Bb[j][q]) for j in R], lower) for q in R] for r in R]
    def rm(u, Aa, lower): return [combine(enc, [(u[j], Aa[j][q]) for j in R], lower) for q in R]
    def mv(Aa, v, lower): return [combine(enc, [(Aa[r][j], v[j]) for j in R], lower) for r in R]
    def dot(u, v, lower): return combine(enc, [(u[j], v[j]) for j in R], lower)
    for t in range(k):
        t1 = (t + 1) % k
        for l, r in HEAD:                      # s b -> o s'
            lhs = mm(H[l[0]][t], T[l[1]][t], True); rhs = mm(T[r[0]][t1], H[r[1]][t], False)
            for a in R:
                for b in R: geq(enc, lhs[a][b], rhs[a][b])
        # end rules
        lhs = mv(H['A'][t], Vv[t], True); rhs = mv(T['0'][t1], mv(H['B'][t], Vv[t], False), False)
        for a in R: geq(enc, lhs[a], rhs[a])
        lhs = mv(H['B'][t], Vv[t], True); rhs = mv(T['1'][t1], mv(H['C'][t], Vv[t], False), False)
        for a in R: geq(enc, lhs[a], rhs[a])
        lhs = mv(H['C'][t], Vv[t], True)
        for a in R: geq(enc, lhs[a], Vv[t1][a])
        for i, b, j, s in TICK:
            lhs = rm(U[i][t], T[b][t], True); rhs = rm(U[j][t1], H[s][t], False)
            for a in R: geq(enc, lhs[a], rhs[a])
        for i, j, s in TICK_EMPTY:
            geq(enc, dot(U[i][t], Vv[t], True), dot(rm(U[j][t1], H[s][t], False), Vv[t], False))
    S = {}
    for (i, w, j, lab) in locks:
        for t in range(k):
            lhs = U[i][t]
            for ch in w: lhs = rm(lhs, T[ch][t], True)
            sv = enc.new(); S[(i, lab, t)] = sv
            for a in R:
                geq(enc, lhs[a], U[j][t][a]); geq(enc, lhs[a], U[j][t][a], guard=sv, strict=True)
    return enc, T, H, U, Vv, S

def solve(D, c, k, locks, need=1, verbose=True, groups=True):
    enc, T, H, U, Vv, S = build(D, c, k, locks)
    sol = Cadical153(bootstrap_with=enc.cl)
    keys = list(S)
    # a lock rule counts as strict only if it is strict for every tick label
    G = {}
    for (i, lab, t) in keys: G.setdefault((i, lab), []).append(S[(i, lab, t)])
    gv = {}
    for g, lits in G.items():
        x = enc.new(); gv[g] = x
        for l in lits: sol.add_clause([-x, l])
    if need == 1: sol.add_clause(list(gv.values()))
    else:
        from pysat.card import CardEnc
        for cl in CardEnc.atleast(lits=list(gv.values()), bound=need, top_id=enc.n).clauses: sol.add_clause(cl)
    t0 = time.time(); ok = sol.solve(); dt = time.time() - t0
    if verbose: print(f"asatk D={D} c={c} k={k} locks={len(locks)} need={need}: {'sat' if ok else 'unsat'} ({dt:.1f}s, {enc.n} vars, {len(enc.cl)} clauses)", flush=True)
    if not ok: return None
    model = set(l for l in sol.get_model() if l > 0)
    def val(q):
        v = None
        for t, l in enumerate(q.ge):
            if l in model: v = t
            else: break
        return v
    R = range(D)
    return {"D": D, "k": k,
            "T": {b: [[[val(T[b][t][r][q]) for q in R] for r in R] for t in range(k)] for b in '01'},
            "H": {s: [[[val(H[s][t][r][q]) for q in R] for r in R] for t in range(k)] for s in 'ABC'},
            "u": [[[val(U[i][t][q]) for q in R] for t in range(k)] for i in range(6)],
            "v": [[val(Vv[t][q]) for q in R] for t in range(k)],
            "strict": [list(g) for g in gv if gv[g] in model]}

if __name__ == "__main__":
    D = int(sys.argv[1]); c = int(sys.argv[2]); k = int(sys.argv[3]); need = int(sys.argv[4]); locks = pick(sys.argv[5])
    sol = solve(D, c, k, locks, need)
    if sol:
        allk = {(l[0], l[3]) for l in LOCK}; kept = {(l[0], l[3]) for l in locks}
        sol["removed"] = sorted([list(g) for g in allk - kept])
        print(json.dumps(sol))
