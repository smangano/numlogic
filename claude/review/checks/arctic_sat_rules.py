"""Which rewriting rules of a scanner's tick system can fire only finitely often?  (arctic search, any machine)

Rules: head rules, end rules, tick rules (with phases and weak lock rules when the machine has locks, see arctic_sat_scanner.py).
Rounds: every remaining rule weak, at least one remaining head/end/tick rule strict; strict rules are removed and the search repeats.
A removed rule fires finitely often on every run (relative termination).  Nothing removed means no certificate of this size.
Usage (repository root): python3 claude/review/checks/arctic_sat_rules.py CODE D c
"""
import sys, time, json
sys.path.insert(0, "claude/review/checks"); sys.path.insert(0, "claude/machines")
from pysat.solvers import Cadical153
from arctic_sat_13814 import Enc, entry, combine, geq
from arctic_sat_scanner import system

def build(S, D, c, live):
    enc = Enc(); L = '01ABC'; P = len(S['phases'])
    M = {x: [[entry(enc, c) for k in range(D)] for r in range(D)] for x in L}
    U = [[entry(enc, c) for k in range(D)] for i in range(P)]
    Vv = [entry(enc, c) for k in range(D)]
    for x in L: enc.add([M[x][0][0].ge[0]])
    for i in range(P): enc.add([U[i][0].ge[0]])
    enc.add([Vv[0].ge[0]])
    def mm(Aa, Bb, lower): return [[combine(enc, [(Aa[r][j], Bb[j][k]) for j in range(D)], lower) for k in range(D)] for r in range(D)]
    def rm(u, Aa, lower): return [combine(enc, [(u[j], Aa[j][k]) for j in range(D)], lower) for k in range(D)]
    def mv(Aa, v, lower): return [combine(enc, [(Aa[r][j], v[j]) for j in range(D)], lower) for r in range(D)]
    def dot(u, v, lower): return combine(enc, [(u[j], v[j]) for j in range(D)], lower)
    St = {}
    def cmp(key, pairs):
        if key not in live: return
        sv = enc.new(); St[key] = sv
        for l, r in pairs:
            geq(enc, l, r); geq(enc, l, r, guard=sv, strict=True)
    for l, r in S['HEAD']:
        lhs = mm(M[l[0]], M[l[1]], True); rhs = mm(M[r[0]], M[r[1]], False)
        cmp(('head', l, r), [(lhs[a][b], rhs[a][b]) for a in range(D) for b in range(D)])
    for s, r in S['END']:
        lhs = mv(M[s], Vv, True); rhs = Vv
        for ch in reversed(r): rhs = mv(M[ch], rhs, False)
        cmp(('end', s, r), [(lhs[a], rhs[a]) for a in range(D)])
    for i, b, j, s in S['TICK']:
        lhs = rm(U[i], M[b], True); rhs = rm(U[j], M[s], False)
        cmp(('tick', i, b, j, s), [(lhs[a], rhs[a]) for a in range(D)])
    for i, j, s in S['TICK_EMPTY']:
        cmp(('tick$', i, j, s), [(dot(U[i], Vv, True), dot(rm(U[j], M[s], False), Vv, False))])
    for (i, w, j, lab) in S['LOCK']:
        lhs = U[i]
        for ch in w: lhs = rm(lhs, M[ch], True)
        for a in range(D): geq(enc, lhs[a], U[j][a])
    return enc, St

if __name__ == "__main__":
    code = int(sys.argv[1]); D = int(sys.argv[2]); c = int(sys.argv[3])
    S = system(code)
    live = set([('head', l, r) for l, r in S['HEAD']] + [('end', s, r) for s, r in S['END']] +
               [('tick', *t) for t in S['TICK']] + [('tick$', *t) for t in S['TICK_EMPTY']])
    total = len(live); removed = []
    while live:
        enc, St = build(S, D, c, live)
        sol = Cadical153(bootstrap_with=enc.cl); sol.add_clause(list(St.values()))
        t0 = time.time(); ok = sol.solve()
        if not ok: break
        model = set(l for l in sol.get_model() if l > 0)
        got = [k for k, sv in St.items() if sv in model]; removed += got; live -= set(got)
    print(f"RESULT {code} D={D} c={c}: removed {len(removed)} of {total} rules: {removed}", flush=True)
