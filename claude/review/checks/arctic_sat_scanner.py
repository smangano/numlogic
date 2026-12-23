"""Arctic (max-plus) matrix interpretation search for the lock system of any 3-state scanner.

The rewriting system is built from the table alone (see scanner_locks.py for how phases and locks are found):
  head rules   s b -> o s'             for (s', o) = T[s, b]
  end rules    s $ -> $  (s quiet)     s $ -> o s' $  otherwise, with (s', o) = T[s, 0]
  tick rules   L_i b -> L_i' s'        L_i $ -> L_i' s' $     (start state of phase i reads b, its output is dropped)
  lock rules   L_i p -> L_j            for each minimal frozen periodic low block p at phase i
All rules weakly decreasing, at least `need` of the chosen lock rules strictly decreasing.
Usage (repository root): python3 claude/review/checks/arctic_sat_scanner.py CODE D c [need] [K] [lockspec]
  lockspec: all (default), or comma list of lock indices as printed.
"""
import sys, time, json
sys.path.insert(0, "claude/review/checks"); sys.path.insert(0, "claude/machines")
from pysat.solvers import Cadical153
from arctic_sat_13814 import Enc, entry, combine, geq
from scanner_locks import find, quiet_set

SL = 'ABC'
def system(code, K=8, extra_phases=()):
    T, phases, locks = find(code, K=K)
    ph = list(phases)
    for p in list(ph) + list(extra_phases):                      # close under rotation
        for r in range(len(p)):
            q = p[r:] + p[:r]
            if q not in ph: ph.append(q)
    idx = {p: i for i, p in enumerate(ph)}
    quiet = quiet_set(T, 3)
    HEAD = [(SL[s] + str(b), str(T[s, b][1]) + SL[T[s, b][0]]) for s in range(3) for b in range(2)]
    END = [(SL[s], '' if s in quiet else str(T[s, 0][1]) + SL[T[s, 0][0]]) for s in range(3)]
    TICK = [(i, str(b), idx[p[1:] + p[:1]], SL[T[p[0], b][0]]) for i, p in enumerate(ph) for b in range(2)]
    TICK_EMPTY = [(i, idx[p[1:] + p[:1]], SL[T[p[0], 0][0]]) for i, p in enumerate(ph)]
    from scanner_locks import lock_at
    LOCK = []
    for i, p in enumerate(ph):
        fl = locks.get(p)
        if fl is None:                                           # a rotation not visited by find
            fl = []
            for k in range(1, K + 1):
                for w in range(1 << k):
                    if any((w & ((1 << k2) - 1)) == w2 for (w2, k2, _) in fl): continue
                    r = lock_at(T, p, w, k)
                    if r is not None: fl.append((w, k, r))
        for w, k, r in fl:
            LOCK.append((i, ''.join(str((w >> j) & 1) for j in range(k)), idx[r], len(LOCK)))
    return dict(T=T, phases=ph, HEAD=HEAD, END=END, TICK=TICK, TICK_EMPTY=TICK_EMPTY, LOCK=LOCK)

def build(S, D, c, locks):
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
    for l, r in S['HEAD']:
        lhs = mm(M[l[0]], M[l[1]], True); rhs = mm(M[r[0]], M[r[1]], False)
        for a in range(D):
            for b in range(D): geq(enc, lhs[a][b], rhs[a][b])
    for s, r in S['END']:
        lhs = mv(M[s], Vv, True); rhs = Vv
        for ch in reversed(r): rhs = mv(M[ch], rhs, False)
        for a in range(D): geq(enc, lhs[a], rhs[a])
    for i, b, j, s in S['TICK']:
        lhs = rm(U[i], M[b], True); rhs = rm(U[j], M[s], False)
        for a in range(D): geq(enc, lhs[a], rhs[a])
    for i, j, s in S['TICK_EMPTY']:
        geq(enc, dot(U[i], Vv, True), dot(rm(U[j], M[s], False), Vv, False))
    St = {}
    for (i, w, j, lab) in locks:
        lhs = U[i]
        for ch in w: lhs = rm(lhs, M[ch], True)
        sv = enc.new(); St[lab] = sv
        for a in range(D):
            geq(enc, lhs[a], U[j][a]); geq(enc, lhs[a], U[j][a], guard=sv, strict=True)
    return enc, M, U, Vv, St

def solve(S, D, c, locks, need=1, verbose=True):
    enc, M, U, Vv, St = build(S, D, c, locks)
    sol = Cadical153(bootstrap_with=enc.cl)
    keys = list(St)
    if need == 1: sol.add_clause([St[k] for k in keys])
    else:
        from pysat.card import CardEnc
        for cl in CardEnc.atleast(lits=[St[k] for k in keys], bound=need, top_id=enc.n).clauses: sol.add_clause(cl)
    t0 = time.time(); ok = sol.solve(); dt = time.time() - t0
    if verbose: print(f"asat D={D} c={c} locks={len(locks)} need={need}: {'sat' if ok else 'unsat'} ({dt:.1f}s, {enc.n} vars, {len(enc.cl)} clauses)", flush=True)
    if not ok: return None
    model = set(l for l in sol.get_model() if l > 0)
    def val(q):
        v = None
        for t, l in enumerate(q.ge):
            if l in model: v = t
            else: break
        return v
    return {"D": D, "M": {x: [[val(M[x][r][k]) for k in range(D)] for r in range(D)] for x in '01ABC'},
            "u": [[val(U[i][k]) for k in range(D)] for i in range(len(U))], "v": [val(Vv[k]) for k in range(D)],
            "strict": [k for k in keys if St[k] in model]}

if __name__ == "__main__":
    code = int(sys.argv[1]); D = int(sys.argv[2]); c = int(sys.argv[3])
    need = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    K = int(sys.argv[5]) if len(sys.argv) > 5 else 8
    S = system(code, K)
    print("phases", [''.join(map(str, p)) for p in S['phases']]); print("locks", S['LOCK'])
    spec = sys.argv[6] if len(sys.argv) > 6 else "all"
    locks = S['LOCK'] if spec == "all" else [l for l in S['LOCK'] if str(l[3]) in spec.split(",")]
    sol = solve(S, D, c, locks, need)
    if sol: print(json.dumps(sol))
