"""Search for copy-register ("deterministic weighted automaton", DWA) certificates.

Template.  n registers.  Every letter x in a,b,e,f,g maps register j to
    new_j = old_{t_x(j)} + w_x(j)      or the constant w_x(j)  (t_x(j) = sink).
The leading letter c sets register j to the constant kappa(j).  An end marker m
reads register start(m).  This is the row form of Codex's 17-dimensional ALT
certificate (CollatzPeriodicCertificate.py): a natural matrix interpretation
whose rows have at most one unit entry plus an offset.  Read from the right end
of the word it is a deterministic automaton with additive weights.

A weak rule l ->= r must hold on arbitrary register contents: for every j the
two sides read the same old register (or the right side reads a constant) and
the left offset is at least the right offset.  An end rule compares the two
markers' registers the same way, strictly when it is the rule being removed.

Usage: dwa.py SYSTEM n [K] [KC] [mode] [seconds] [workers]
"""
import sys, time, json
from ortools.sat.python import cp_model

BITS, TRITS = "ab", "efg"
SWAPS = [(BITS[b] + TRITS[t], TRITS[(3*b+t)//2] + BITS[(3*b+t) % 2]) for b in range(2) for t in range(3)]
LEAD = [("e", "b"), ("f", "aa"), ("g", "ab")]          # c e -> c b, etc. (without the c)

SYSTEMS = {
    # name: list of (lhs digits, lhs marker, rhs digits, rhs marker)
    "ALT":  [("aaa", "d", "ee", "z"), ("bbb", "z", "gg", "d")],
    "AP":   [("aaa", "d", "ee", "d"), ("bbb", "d", "gg", "d")],
    "NO11": [("aaa", "d", "ee", "d"), ("aaa", "z", "ee", "d"), ("bbb", "d", "gg", "z")],
    "P001": [("aaa", "d", "ee", "z"), ("aaa", "z", "ee", "y"), ("bbb", "y", "gg", "d")],
    "P011": [("aaa", "d", "ee", "z"), ("bbb", "z", "gg", "y"), ("bbb", "y", "gg", "d")],
    "ONLY0": [("aaa", "d", "ee", "d")],
    "ONLY1": [("bbb", "d", "gg", "d")],
}


def build(system, n, K, KC, mode, symmetry=True):
    rules = SYSTEMS[system]
    m = cp_model.CpModel()
    S = n                                                  # sink
    t = {x: [m.NewIntVar(0, n, f"t{x}{j}") for j in range(n)] + [m.NewConstant(S)] for x in "abefg"}
    w = {x: [m.NewIntVar(0, K, f"w{x}{j}") for j in range(n)] + [m.NewConstant(0)] for x in "abefg"}
    kap = [m.NewIntVar(0, KC, f"k{j}") for j in range(n)] + [m.NewConstant(0)]
    markers = sorted({r[1] for r in rules} | {r[3] for r in rules})
    start = {mk: m.NewIntVar(0, n-1, f"s{mk}") for mk in markers}
    m.Add(start[markers[0]] == 0)
    if symmetry:
        # every register is a marker's register or is read by a lower-numbered one
        for j in range(1, n):
            lits = []
            for x in "abefg":
                for i in range(j):
                    b = m.NewBoolVar(f"p{x}{i}_{j}")
                    m.Add(t[x][i] == j).OnlyEnforceIf(b); m.Add(t[x][i] != j).OnlyEnforceIf(b.Not())
                    lits.append(b)
            for mk in markers[1:]:
                b = m.NewBoolVar(f"pm{mk}_{j}")
                m.Add(start[mk] == j).OnlyEnforceIf(b); m.Add(start[mk] != j).OnlyEnforceIf(b.Not())
                lits.append(b)
            m.AddBoolOr(lits)
    cnt = [0]

    def step(state, x):
        """state: IntVar or int.  Returns (next state, weight)."""
        if isinstance(state, int):
            return t[x][state], w[x][state]
        cnt[0] += 1
        ns = m.NewIntVar(0, n, f"ns{cnt[0]}")
        wt = m.NewIntVar(0, K, f"wt{cnt[0]}")
        m.AddElement(state, t[x], ns)
        m.AddElement(state, w[x], wt)
        return ns, wt

    def run(state, word):
        """Read word from its right end.  Returns (final state, list of weights)."""
        ws = []
        for x in reversed(word):
            state, wt = step(state, x)
            ws.append(wt)
        return state, ws

    def same_or_const(sl, sr):
        cnt[0] += 1
        b = m.NewBoolVar(f"c{cnt[0]}")
        m.Add(sr == S).OnlyEnforceIf(b)
        m.Add(sl == sr).OnlyEnforceIf(b.Not())

    for l, r in SWAPS:
        for j in range(n):
            sl, wl = run(j, l)
            sr, wr = run(j, r)
            same_or_const(sl, sr)
            m.Add(sum(wl) >= sum(wr))
    for l, r in LEAD:
        for j in range(n):
            sl, wl = run(j, l)
            sr, wr = run(j, r)
            cnt[0] += 1
            kl = m.NewIntVar(0, KC, f"kl{cnt[0]}"); kr = m.NewIntVar(0, KC, f"kr{cnt[0]}")
            m.AddElement(sl, kap, kl); m.AddElement(sr, kap, kr)
            m.Add(sum(wl) + kl >= sum(wr) + kr)
    stricts = []
    for i, (l, ml, r, mr) in enumerate(rules):
        sl, wl = run(start[ml], l)
        sr, wr = run(start[mr], r)
        same_or_const(sl, sr)
        b = m.NewBoolVar(f"strict{i}")
        m.Add(sum(wl) >= sum(wr) + 1).OnlyEnforceIf(b)
        m.Add(sum(wl) >= sum(wr)).OnlyEnforceIf(b.Not())
        stricts.append(b)
    if mode == "all":
        m.AddBoolAnd(stricts)
    elif mode == "any":
        m.AddBoolOr(stricts)
    else:                                                 # "first": rule 0 strict
        m.Add(stricts[int(mode)] == 1)
    return m, dict(t=t, w=w, kap=kap, start=start, stricts=stricts)


def extract(solver, v, n):
    return dict(
        n=n,
        t={x: [solver.Value(a) for a in v["t"][x][:n]] for x in "abefg"},
        w={x: [solver.Value(a) for a in v["w"][x][:n]] for x in "abefg"},
        kap=[solver.Value(a) for a in v["kap"][:n]],
        start={k: solver.Value(a) for k, a in v["start"].items()},
        strict=[solver.Value(a) for a in v["stricts"]],
    )


def verify(system, sol):
    """Independent check with explicit affine maps (source, offset) composed as functions."""
    n = sol["n"]
    def letter(x):
        return [(None if sol["t"][x][j] == n else sol["t"][x][j], sol["w"][x][j]) for j in range(n)]
    L = {x: letter(x) for x in "abefg"}
    def compose(word):
        rows = [(j, 0) for j in range(n)]
        for x in reversed(word):                           # rightmost letter applied last
            rows = [(None, o) if s is None else (L[x][s][0], o + L[x][s][1]) for s, o in rows]
        return rows
    def ge(a, b, strict=False):
        return (b[0] is None or a[0] == b[0]) and a[1] >= b[1] + int(strict)
    for l, r in SWAPS:
        assert all(ge(x, y) for x, y in zip(compose(l), compose(r))), (l, r)
    def lead(word):
        return [o + (0 if s is None else sol["kap"][s]) for s, o in compose(word)]
    for l, r in LEAD:
        assert all(x >= y for x, y in zip(lead(l), lead(r))), (l, r)
    out = []
    for (l, ml, r, mr), st in zip(SYSTEMS[system], sol["strict"]):
        a = compose(l)[sol["start"][ml]]; b = compose(r)[sol["start"][mr]]
        assert ge(a, b, bool(st)), (l, ml, r, mr)
        out.append((a, b))
    return out


def solve(system, n, K=2, KC=8, mode="all", seconds=600, workers=16, log=False):
    model, v = build(system, n, K, KC, mode)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = workers
    solver.parameters.log_search_progress = log
    t0 = time.time()
    status = solver.Solve(model)
    name = solver.StatusName(status)
    sol = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sol = extract(solver, v, n)
        verify(system, sol)
    return name, time.time() - t0, sol


if __name__ == "__main__":
    a = sys.argv[1:]
    system, n = a[0], int(a[1])
    K = int(a[2]) if len(a) > 2 else 2
    KC = int(a[3]) if len(a) > 3 else 8
    mode = a[4] if len(a) > 4 else "all"
    seconds = float(a[5]) if len(a) > 5 else 600
    workers = int(a[6]) if len(a) > 6 else 16
    name, dt, sol = solve(system, n, K, KC, mode, seconds, workers)
    print(json.dumps(dict(system=system, n=n, K=K, KC=KC, mode=mode, status=name, seconds=round(dt, 1), sol=sol)), flush=True)
