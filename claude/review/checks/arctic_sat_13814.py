"""SAT search (order encoding, CaDiCaL) for a max-plus matrix interpretation of the 13814 remainder system.

Entries are -inf or 0..c.  All rules weakly decreasing; at least `need` of the listed lock rules strictly decreasing.
Needs python-sat (pip install python-sat).
Usage (from the repository root): python3 claude/review/checks/arctic_sat_13814.py D c need locks [removed-locks] [pad]     locks e.g. W, V, all, or a list like W0,W2,W4
  pad (optional, added 2026-12-23 after the original searches): also require  M_0 (x) v = v,  that is, the rules
  $ -> 0$ and 0$ -> $ are both weak.  Then high zeros never change the value of a word, so the value is a function
  of the integer, and a lock on a remainder shorter than five cells is covered by the rules.
"""
import sys, time, json, itertools
sys.path.insert(0, "claude/review/checks")
from pysat.solvers import Cadical153
from srs_13814 import HEAD, END, TICK, TICK_EMPTY, LOCK

class Enc:
    def __init__(self):
        self.n = 0; self.cl = []
        self.T = self.new(); self.cl.append([self.T])
    def new(self):
        self.n += 1; return self.n
    def add(self, c): self.cl.append(c)

class Q:
    """An arctic quantity: ge[t] is a literal for 'value >= t' (t=0 means finite); beyond ub it is false."""
    __slots__ = ("ge",)
    def __init__(self, ge): self.ge = ge
    @property
    def ub(self): return len(self.ge) - 1
    def lit(self, t, enc): return self.ge[t] if 0 <= t <= self.ub else -enc.T

def entry(enc, c):
    ge = [enc.new() for _ in range(c + 1)]
    for t in range(c): enc.add([-ge[t + 1], ge[t]])
    return Q(ge)

def combine(enc, pairs, lower):
    """max over (Y,Z) in pairs of Y+Z.  lower=True: result literal implies the truth; False: truth implies literal."""
    ub = max(y.ub + z.ub for y, z in pairs)
    ge = [enc.new() for _ in range(ub + 1)]
    for t in range(ub): enc.add([-ge[t + 1], ge[t]])
    for t in range(ub + 1):
        if lower:
            sels = []
            for y, z in pairs:
                for a in range(max(0, t - z.ub), min(y.ub, t) + 1):
                    s = enc.new(); enc.add([-s, y.ge[a]]); enc.add([-s, z.ge[t - a]]); sels.append(s)
            enc.add([-ge[t]] + sels)
        else:
            for y, z in pairs:
                for a in range(max(0, t - z.ub), min(y.ub, t) + 1):
                    enc.add([-y.ge[a], -z.ge[t - a], ge[t]])
    return Q(ge)

def geq(enc, lhs, rhs, guard=None, strict=False):
    """lhs (lower form) >= rhs (upper form); strict: lhs >= rhs+1 wherever rhs is finite."""
    for t in range(rhs.ub + 1):
        c = [-rhs.ge[t], lhs.lit(t + (1 if strict else 0), enc)]
        if guard is not None: c = [-guard] + c
        enc.add(c)

def build(D, c, locks, need, pad=False):
    enc = Enc(); L = '01ABC'
    M = {x: [[entry(enc, c) for k in range(D)] for r in range(D)] for x in L}
    U = [[entry(enc, c) for k in range(D)] for i in range(6)]
    Vv = [entry(enc, c) for k in range(D)]
    for x in L: enc.add([M[x][0][0].ge[0]])
    for i in range(6): enc.add([U[i][0].ge[0]])
    enc.add([Vv[0].ge[0]])
    def mm(Aa, Bb, lower): return [[combine(enc, [(Aa[r][j], Bb[j][k]) for j in range(D)], lower) for k in range(D)] for r in range(D)]
    def rm(u, Aa, lower): return [combine(enc, [(u[j], Aa[j][k]) for j in range(D)], lower) for k in range(D)]
    def mv(Aa, v, lower): return [combine(enc, [(Aa[r][j], v[j]) for j in range(D)], lower) for r in range(D)]
    def dot(u, v, lower): return combine(enc, [(u[j], v[j]) for j in range(D)], lower)
    for l, r in HEAD:
        lhs = mm(M[l[0]], M[l[1]], True); rhs = mm(M[r[0]], M[r[1]], False)
        for a in range(D):
            for b in range(D): geq(enc, lhs[a][b], rhs[a][b])
    for s, r in END:
        lhs = mv(M[s], Vv, True); rhs = Vv
        for ch in reversed(r): rhs = mv(M[ch], rhs, False)
        for a in range(D): geq(enc, lhs[a], rhs[a])
    for i, b, j, s in TICK:
        lhs = rm(U[i], M[b], True); rhs = rm(U[j], M[s], False)
        for a in range(D): geq(enc, lhs[a], rhs[a])
    for i, j, s in TICK_EMPTY:
        geq(enc, dot(U[i], Vv, True), dot(rm(U[j], M[s], False), Vv, False))
    if pad:
        up = mv(M['0'], Vv, False); lo = mv(M['0'], Vv, True)
        for a in range(D):
            geq(enc, Vv[a], up[a]); geq(enc, lo[a], Vv[a])
    S = {}
    for (i, w, j, lab) in locks:
        lhs = U[i]
        for ch in w: lhs = rm(lhs, M[ch], True)
        sv = enc.new(); S[(i, lab)] = sv
        for a in range(D):
            geq(enc, lhs[a], U[j][a]); geq(enc, lhs[a], U[j][a], guard=sv, strict=True)
    return enc, M, U, Vv, S

def solve(D, c, locks, need=1, verbose=True, limit=None, pad=False):
    enc, M, U, Vv, S = build(D, c, locks, need, pad)
    sol = Cadical153(bootstrap_with=enc.cl)
    keys = list(S)
    if need == 1: sol.add_clause([S[k] for k in keys])
    else:
        from pysat.card import CardEnc
        cnf = CardEnc.atleast(lits=[S[k] for k in keys], bound=need, top_id=enc.n)
        for cl in cnf.clauses: sol.add_clause(cl)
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
            "u": [[val(U[i][k]) for k in range(D)] for i in range(6)], "v": [val(Vv[k]) for k in range(D)],
            "strict": [list(k) for k in keys if S[k] in model]}

def pick(spec):
    if spec == "all": return list(LOCK)
    if spec in ("V", "W"): return [l for l in LOCK if l[3] == spec]
    want = {(int(s[1:]), s[0]) for s in spec.split(",") if s}
    return [l for l in LOCK if (l[0], l[3]) in want]

if __name__ == "__main__":
    D = int(sys.argv[1]); c = int(sys.argv[2]); need = int(sys.argv[3]); locks = pick(sys.argv[4])
    extra = sys.argv[5:]; pad = "pad" in extra
    removed = next((a for a in extra if a != "pad"), "")
    sol = solve(D, c, locks, need, pad=pad)
    if sol:
        allk = {(l[0], l[3]) for l in LOCK}; kept = {(l[0], l[3]) for l in locks}
        sol["removed"] = sorted([list(k) for k in allk - kept])
        print(json.dumps(sol))
