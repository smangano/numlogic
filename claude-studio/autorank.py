"""Search for an automatic rank on binary integers that decreases along aligned-pair steps.

Object.  A deterministic automaton with n states and a sink reads the binary
digits of w from the low end, without the leading 1.  Reading bit x in state j
costs wt_x(j) and moves to t_x(j); the sink costs nothing and is absorbing; the
leading 1 costs kappa(state).  R_m(w) is the total cost from the start state of
phase marker m.

Requirement, for every end rule (label e, marker m -> marker m') and every u >= 1:
    R_m(8u + 7e) >= R_m'(9u + 8e) + [the rule is strict].

Why it matters.  A copy-register certificate with n registers (dwa.py; the row
form of Codex's periodic certificates) restricted to pure binary words is such
an automaton, and the weak rules turn the right side of an end rule into the
binary spelling of 9u + 8e without raising the value.  So no automatic rank with
n states implies no copy-register certificate with n registers.  An automatic
rank for AP or NO11 would itself prove termination of that system.

The inequality over all u is checked exactly on the product of the two runs
with the transducer u -> 9u + 8e: P[i, j, tau] is a lower bound for (cost so far
on the left) - (cost so far on the right) over all inputs reaching that product
state.

Usage: autorank.py SYSTEM n K KC mode seconds workers
"""
import sys, time, json, itertools
from ortools.sat.python import cp_model

SYSTEMS = {
    # (label, marker before, marker after)
    "ALT":  [(0, "d", "z"), (1, "z", "d")],
    "AP":   [(0, "d", "d"), (1, "d", "d")],
    "NO11": [(0, "d", "d"), (0, "z", "d"), (1, "d", "z")],
    "P001": [(0, "d", "z"), (0, "z", "y"), (1, "y", "d")],
    "P011": [(0, "d", "z"), (1, "z", "y"), (1, "y", "d")],
    "ONLY0": [(0, "d", "d")],
    "ONLY1": [(1, "d", "d")],
}


def transducer(e):
    """States (pos, buf, carry); pos counts input bits read, capped at 4; buf = (u[i-1], u[i-2], u[i-3])."""
    def step(state, bit):
        pos, buf, carry = state
        s = bit + (buf[2] if pos >= 3 else 0) + carry + (e if pos == 3 else 0)
        return s % 2, (min(pos + 1, 4), (bit, buf[0], buf[1]), s // 2)
    init = (0, (0, 0, 0), 0)
    states, order = {init: 0}, [init]
    trans = {}
    for st in order:
        for bit in (0, 1):
            out, nx = step(st, bit)
            if nx not in states:
                states[nx] = len(order); order.append(nx)
            trans[(states[st], bit)] = (out, states[nx])
    flush = {}
    for st in order:                               # the leading 1 of u arrives in state st
        out, cur = step(st, 1)
        bits = [out]
        for _ in range(8):
            out, cur = step(cur, 0)
            bits.append(out)
        while bits[-1] == 0:
            bits.pop()
        flush[states[st]] = tuple(bits[:-1])       # digits of 9u+8e above those already written, without its leading 1
    return len(order), trans, flush


def reference(e, u):
    """Bits of 9u+8e (low first, without leading 1) via the transducer, for testing."""
    _, trans, flush = transducer(e)
    bits = [int(c) for c in bin(u)[:2:-1]]         # low first, without leading 1
    st, out = 0, []
    for b in bits:
        o, st = trans[(st, b)]
        out.append(o)
    return out + list(flush[st])


def build(system, n, K, KC, mode, symmetry=True):
    rules = SYSTEMS[system]
    m = cp_model.CpModel()
    S = n
    N = n + 1
    L = "ab"
    Tb = {x: [[m.NewBoolVar(f"T{x}{j}_{s}") for s in range(N)] for j in range(n)] for x in L}
    for x in L:
        for j in range(n):
            m.AddExactlyOne(Tb[x][j])
        Tb[x].append([m.NewConstant(0)] * n + [m.NewConstant(1)])
    wt = {x: [m.NewIntVar(0, K, f"w{x}{j}") for j in range(n)] + [m.NewConstant(0)] for x in L}
    kap = [m.NewIntVar(0, KC, f"k{j}") for j in range(n)] + [m.NewConstant(0)]
    markers = sorted({r[1] for r in rules} | {r[2] for r in rules})
    St = {}
    for i, mk in enumerate(markers):
        St[mk] = [m.NewBoolVar(f"S{mk}{j}") for j in range(n)]
        m.AddExactlyOne(St[mk])
    m.Add(St[markers[0]][0] == 1)
    if symmetry == "weak":
        for j in range(1, n):
            m.AddBoolOr([Tb[x][i][j] for x in L for i in range(j)] + [St[mk][j] for mk in markers[1:]])
    elif symmetry:
        # canonical numbering: states in order of first discovery (markers first, then breadth-first, a before b)
        nm = len(markers) - 1
        F = [None]
        for j in range(1, n):
            f = m.NewIntVar(0, nm + 2 * n - 1, f"F{j}")
            cands = [(k, St[mk][j]) for k, mk in enumerate(markers[1:])] + \
                    [(nm + 2 * i + xi, Tb[x][i][j]) for i in range(n) for xi, x in enumerate(L) if i != j]
            m.AddBoolOr([lit for _, lit in cands])
            for key, lit in cands:
                m.Add(f <= key).OnlyEnforceIf(lit)
            # f is attained: f >= key for the smallest true candidate
            for idx, (key, lit) in enumerate(cands):
                m.AddBoolOr([l2 for k2, l2 in cands if k2 < key] + [lit.Not()]) if False else None
            sel = [m.NewBoolVar(f"Fs{j}_{key}") for key, _ in cands]
            m.AddExactlyOne(sel)
            for sv, (key, lit) in zip(sel, cands):
                m.AddImplication(sv, lit)
                m.Add(f == key).OnlyEnforceIf(sv)
            F.append(f)
        for j in range(2, n):
            m.Add(F[j - 1] < F[j])

    cnt = [0]
    cache = {}
    def table(word, withk):
        """For reading the bit tuple `word` (first element first): one-hot end state and exact cost per start state."""
        key = (word, withk)
        if key in cache:
            return cache[key]
        if not word:
            End = [[m.NewConstant(int(s == j)) for s in range(N)] for j in range(N)]
            Cost = [kap[j] if withk else m.NewConstant(0) for j in range(N)]
            hi = KC if withk else 0
        else:
            x = L[word[0]]
            pEnd, pCost, phi = table(word[1:], withk)
            hi = phi + K
            End, Cost = [], []
            for j in range(n):
                cnt[0] += 1
                e = [m.NewBoolVar(f"E{cnt[0]}_{s}") for s in range(N)]
                c = m.NewIntVar(0, hi, f"C{cnt[0]}")
                m.AddExactlyOne(e)
                for mid in range(N):
                    m.Add(c == wt[x][j] + pCost[mid]).OnlyEnforceIf(Tb[x][j][mid])
                    for s in range(N):
                        m.AddImplication(Tb[x][j][mid], e[s]).OnlyEnforceIf(pEnd[mid][s]) if False else \
                            m.AddBoolOr([Tb[x][j][mid].Not(), pEnd[mid][s].Not(), e[s]])
                End.append(e); Cost.append(c)
            End.append([m.NewConstant(0)] * n + [m.NewConstant(1)])
            Cost.append(m.NewConstant(0))
        cache[key] = (End, Cost, hi)
        return cache[key]

    stricts = []
    info = []
    for ri, (e, mb, ma) in enumerate(rules):
        b = m.NewBoolVar(f"strict{ri}"); stricts.append(b)
        ntau, trans, flush = transducer(e)
        big = N * N * ntau * K + KC + 4 * K + 2
        low = -(KC + 4 * K + 2)
        Reach = [[[m.NewBoolVar(f"R{ri}_{i}_{j}_{t}") for t in range(ntau)] for j in range(N)] for i in range(N)]
        P = [[[m.NewIntVar(low, big, f"P{ri}_{i}_{j}_{t}") for t in range(ntau)] for j in range(N)] for i in range(N)]
        # start: the left side has read its three low bits (e,e,e); the right side nothing
        End3, Cost3, _ = table((e, e, e), False)
        for q in range(n):
            for i in range(N):
                for j in range(n):
                    conds = [St[mb][q], End3[q][i], St[ma][j]]
                    if mb == ma and q != j:
                        continue
                    m.AddBoolOr([c.Not() for c in conds] + [Reach[i][j][0]])
                    m.Add(P[i][j][0] <= Cost3[q]).OnlyEnforceIf(conds)
        for i in range(N):
            for j in range(N):
                for t in range(ntau):
                    # the input ends here: leading 1 of u
                    _, fc, _ = table(flush[t], True)
                    m.Add(P[i][j][t] + kap[i] >= fc[j] + b).OnlyEnforceIf(Reach[i][j][t])
                    for bit in (0, 1):
                        out, t2 = trans[(t, bit)]
                        for i2 in range(N):
                            if i == S and i2 != S:
                                continue
                            for j2 in range(N):
                                if j == S and j2 != S:
                                    continue
                                conds = [Reach[i][j][t], Tb[L[bit]][i][i2], Tb[L[out]][j][j2]]
                                m.AddBoolOr([c.Not() for c in conds] + [Reach[i2][j2][t2]])
                                m.Add(P[i2][j2][t2] <= P[i][j][t] + wt[L[bit]][i] - wt[L[out]][j]).OnlyEnforceIf(conds)
        info.append((Reach, P))
    if mode == "all":
        m.AddBoolAnd(stricts)
    elif mode == "any":
        m.AddBoolOr(stricts)
    else:
        m.Add(stricts[int(mode)] == 1)
    return m, dict(Tb=Tb, wt=wt, kap=kap, St=St, stricts=stricts, markers=markers)


def extract(solver, v, n):
    return dict(
        n=n,
        t={x: [next(s for s in range(n + 1) if solver.Value(v["Tb"][x][j][s])) for j in range(n)] for x in "ab"},
        w={x: [solver.Value(v["wt"][x][j]) for j in range(n)] for x in "ab"},
        kap=[solver.Value(k) for k in v["kap"][:n]],
        start={mk: next(j for j in range(n) if solver.Value(v["St"][mk][j])) for mk in v["markers"]},
        strict=[solver.Value(b) for b in v["stricts"]],
    )


def rank(sol, marker, w):
    n = sol["n"]
    state, total = sol["start"][marker], 0
    for c in bin(w)[:2:-1]:
        x = "ab"[int(c)]
        total += sol["w"][x][state]
        state = sol["t"][x][state]
        if state == n:
            return total
    return total + sol["kap"][state]


def test(system, sol, limit=200000):
    """Brute-force check of the requirement for all u < limit.  Returns the first violation or None."""
    for (e, mb, ma), st in zip(SYSTEMS[system], sol["strict"]):
        for u in range(1, limit):
            if rank(sol, mb, 8 * u + 7 * e) < rank(sol, ma, 9 * u + 8 * e) + st:
                return (e, mb, ma, u)
    return None


def solve(system, n, K=1, KC=6, mode="all", seconds=600, workers=16, log=False):
    model, v = build(system, n, K, KC, mode)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = workers
    solver.parameters.log_search_progress = log
    t0 = time.time()
    status = solver.Solve(model)
    sol = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sol = extract(solver, v, n)
        sol["violation"] = test(system, sol)
    return solver.StatusName(status), time.time() - t0, sol


if __name__ == "__main__":
    for e in (0, 1):                                 # transducer self-test
        for u in range(1, 3000):
            v = 9 * u + 8 * e
            assert reference(e, u) == [int(c) for c in bin(v)[:2:-1]], (e, u)
    a = sys.argv[1:]
    system, n = a[0], int(a[1])
    K = int(a[2]) if len(a) > 2 else 1
    KC = int(a[3]) if len(a) > 3 else 6
    mode = a[4] if len(a) > 4 else "all"
    seconds = float(a[5]) if len(a) > 5 else 600
    workers = int(a[6]) if len(a) > 6 else 16
    name, dt, sol = solve(system, n, K, KC, mode, seconds, workers)
    print(json.dumps(dict(system=system, n=n, K=K, KC=KC, mode=mode, status=name, seconds=round(dt, 1), sol=sol)), flush=True)
