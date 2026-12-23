"""Arctic search for a proof that a scanner's remainder runs down to a short word ("empties").

Same letters and head/end/lock rules as arctic_sat_scanner.py, but ticks are guarded: a tick at phase i
needs a window of k_i settled cells that is not a lock (k_i = longest lock at phase i), so locks have priority:
    L_i b w -> L_i' s' w        for every window b w of k_i tape letters that does not start with a lock
There is no rule for a remainder shorter than the window: those configurations are the normal forms.
Head, end and lock rules are weak.  Guarded ticks are removed in rounds: each round asks for one more
interpretation in which every remaining rule is weak and at least one remaining tick is strict.
If every tick is removed, every run reaches a remainder shorter than the window (relative termination, Geser 1990).
Usage (repository root): python3 claude/review/checks/arctic_sat_empty.py CODE D c [out.json]
"""
import sys, time, json, itertools
sys.path.insert(0, "claude/review/checks"); sys.path.insert(0, "claude/machines")
from pysat.solvers import Cadical153
from arctic_sat_13814 import Enc, entry, combine, geq
from arctic_sat_scanner import system

def guarded_ticks(S):
    ticks = []
    for i, p in enumerate(S['phases']):
        lw = [w for (pi, w, pj, lab) in S['LOCK'] if pi == i]
        k = max([len(w) for w in lw], default=1)
        tk = {b: (j, s) for (pi, b, j, s) in S['TICK'] if pi == i}
        for win in itertools.product('01', repeat=k):
            win = ''.join(win)
            if any(win.startswith(w) for w in lw): continue
            j, s = tk[win[0]]
            ticks.append((i, win, j, s + win[1:]))
    return ticks

def build(S, D, c, ticks, strict_locks=False):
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
    for l, r in S['HEAD']:
        lhs = mm(M[l[0]], M[l[1]], True); rhs = mm(M[r[0]], M[r[1]], False)
        for a in range(D):
            for b in range(D): geq(enc, lhs[a][b], rhs[a][b])
    for s, r in S['END']:
        lhs = mv(M[s], Vv, True); rhs = Vv
        for ch in reversed(r): rhs = mv(M[ch], rhs, False)
        for a in range(D): geq(enc, lhs[a], rhs[a])
    def row(i, w, lower):
        x = U[i]
        for ch in w: x = rm(x, M[ch], lower)
        return x
    for (i, w, j, lab) in S['LOCK']:
        lhs = row(i, w, True)
        for a in range(D): geq(enc, lhs[a], U[j][a])
    St = []
    for (i, w, j, r) in ticks:
        lhs = row(i, w, True); rhs = row(j, r, False); sv = enc.new(); St.append(sv)
        for a in range(D):
            geq(enc, lhs[a], rhs[a]); geq(enc, lhs[a], rhs[a], guard=sv, strict=True)
    return enc, M, U, Vv, St

def round_(S, D, c, ticks):
    enc, M, U, Vv, St = build(S, D, c, ticks)
    sol = Cadical153(bootstrap_with=enc.cl); sol.add_clause(St)
    t0 = time.time(); ok = sol.solve(); dt = time.time() - t0
    print(f"  D={D} c={c} ticks left={len(ticks)}: {'sat' if ok else 'unsat'} ({dt:.1f}s)", flush=True)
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
            "strict": [list(ticks[n]) for n, sv in enumerate(St) if sv in model]}

if __name__ == "__main__":
    code = int(sys.argv[1]); D = int(sys.argv[2]); c = int(sys.argv[3])
    S = system(code); ticks = guarded_ticks(S); rounds = []
    print("phases", [''.join(map(str, p)) for p in S['phases']], "locks", [(l[0], l[1], l[2]) for l in S['LOCK']], "guarded ticks", len(ticks))
    while ticks:
        r = round_(S, D, c, ticks)
        if r is None: break
        rounds.append(r); ticks = [t for t in ticks if list(t) not in r["strict"]]
        print("   strict:", r["strict"])
    print("RESULT", code, "all ticks removed" if not ticks else f"{len(ticks)} ticks remain: {ticks}")
    if len(sys.argv) > 4: json.dump({"code": code, "rounds": rounds, "remaining": ticks}, open(sys.argv[4], "w"))
