"""SAT search for a marked closed set of a three-state scanner.

Certificate: a DFA A with k states that reads the n cells below the marker
(low cell first), and a table acc[a][v] over the words v < 2^c above the marker.
Conditions: acc[a][0] for every a (every seed below 2^n is accepted), and the
accepted set is closed under one tick with the marker fixed. Then every orbit
from a seed below 2^n stays below 2^(n+c), for every n >= 1.

Usage (repository root): python3 -B marked_closed_set.py CODE K C [out.json]
"""
import sys, json, itertools, time
sys.path.insert(0, "claude/machines")
from show import dec
from pysat.solvers import Cadical153

def quiet_states(T):
    out = set()
    for q in range(3):
        t, ok = q, True
        for _ in range(6):
            ok &= T[t, 0][1] == 0; t = T[t, 0][0]
        if ok: out.add(q)
    return out

def top_table(T, c):
    """G[q][v] = (first output, value of the remaining outputs) when the scanner
    enters the word v above the marker in state q and runs on into the zeros."""
    quiet = quiet_states(T); G = {}
    for q0 in range(3):
        for v in range(1 << c):
            q, i, outs = q0, 0, []
            while i == 0 or (v >> i) or q not in quiet:
                q, o = T[q, (v >> i) & 1]; outs.append(o); i += 1
            G[q0, v] = (outs[0], sum(o << j for j, o in enumerate(outs[1:])))
    return G

def search(code, k, c):
    T = dec(code, 3); G = top_table(T, c); V = 1 << c
    n = itertools.count(1)
    t = {(a, b, a2): next(n) for a in range(k) for b in range(2) for a2 in range(k)}
    acc = {(a, v): next(n) for a in range(k) for v in range(V)}
    R = {(a, q, a2): next(n) for a in range(k) for q in range(3) for a2 in range(k)}
    S = Cadical153()
    for a in range(k):
        for b in range(2):
            S.add_clause([t[a, b, a2] for a2 in range(k)])
            for x, y in itertools.combinations(range(k), 2):
                S.add_clause([-t[a, b, x], -t[a, b, y]])
        S.add_clause([acc[a, 0]])
    # symmetry: state a+1 may only be a target once state a is (weak ordering)
    for b in range(2):                       # first cell: its output is dropped
        q, _ = T[0, b]
        for a2 in range(k):
            S.add_clause([-t[0, b, a2], R[a2, q, 0]])
    for (a, q, ap), r in R.items():          # later cells
        for b in range(2):
            q2, o = T[q, b]
            for a2 in range(k):
                for ap2 in range(k):
                    S.add_clause([-r, -t[a, b, a2], -t[ap, o, ap2], R[a2, q2, ap2]])
        for v in range(V):                   # the word above the marker
            p0, v2 = G[q, v]
            if v2 >= V:
                S.add_clause([-r, -acc[a, v]])
            else:
                for ap2 in range(k):
                    S.add_clause([-r, -acc[a, v], -t[ap, p0, ap2], acc[ap2, v2]])
    if not S.solve(): return None
    m = set(x for x in S.get_model() if x > 0)
    return {"code": code, "k": k, "c": c,
            "delta": [[next(a2 for a2 in range(k) if t[a, b, a2] in m) for b in range(2)] for a in range(k)],
            "acc": [[v for v in range(V) if acc[a, v] in m] for a in range(k)]}

if __name__ == "__main__":
    code, k, c = map(int, sys.argv[1:4]); t0 = time.time()
    cert = search(code, k, c)
    print(code, "k", k, "c", c, "SAT" if cert else "UNSAT", round(time.time() - t0, 1), "s", flush=True)
    if cert and len(sys.argv) > 4: json.dump(cert, open(sys.argv[4], "w"))
