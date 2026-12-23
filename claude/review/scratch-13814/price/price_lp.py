"""Search for a priced-automaton certificate for a three-state scanner.

Reader: the cascade of the first g scanners (ticks 1..g) run on the input,
low bit first.  Price P(x) = sum over bit positions below the top of
w[reader state, bit] + fee[reader state after the top bit].
Certificate: P(F^k(x)) <= P(x) for every x, with all w >= 1 and fee >= 0.
Checked over all lengths through the cascade of depth g+k with end guesses.
"""
import sys, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

N0 = 3   # scanner not started yet (will drop the first output it is offered)


def table(code):
    return {(q, b): divmod(code // 6 ** (2 * q + b) % 6, 2) for q in range(3) for b in range(2)}


def cascade_step(T, tau, b):
    """One input bit through the whole cascade.  Returns (new tau, outs) where
    outs[m] is the bit scanner m passes on (None if it passed nothing)."""
    new, outs = [], []
    cur = b                       # bit offered to the current scanner (None: nothing offered)
    for s in tau:
        if cur is None:
            new.append(s); outs.append(None); continue
        if s == N0:
            new.append(0); outs.append(None); cur = None; continue
        s2, o = T[s, cur]
        new.append(s2); outs.append(o); cur = o
    return tuple(new), outs


def build(code, g, k):
    """Product graph.  Nodes (tau, ex, ef).  Returns edges as
    (src, dst, [(kind, key, sign), ...]) with kind 'w' or 'fee'."""
    T = table(code)
    D = g + k
    tau0 = (0,) + (N0,) * (D - 1)
    init_reader = (0,) + (N0,) * (g - 1)
    nodes = {}
    edges = []

    def nid(v):
        if v not in nodes: nodes[v] = len(nodes)
        return nodes[v]
    SRC, ACC = nid("SRC"), nid("ACC")
    stack = []
    for ex in (0, 1):
        for ef in (0, 1):
            v = (tau0, ex, ef)
            fresh = v not in nodes
            terms = []
            if ex: terms.append(("fee", init_reader, +1))
            if ef: terms.append(("fee", init_reader, -1))
            edges.append((SRC, nid(v), terms))
            if fresh: stack.append(v)
    while stack:
        v = stack.pop()
        tau, ex, ef = v
        if ex and ef and all(s == 2 for s in tau[:k]):
            edges.append((nodes[v], ACC, []))
        for b in ((0,) if ex else (0, 1)):
            tau2, outs = cascade_step(T, tau, b)
            ok = outs[k - 1]                      # bit of F^k(x) produced on this step, or None
            if ef and ok == 1: continue
            base = []
            if not ex: base.append(("w", (tau[:g], b), +1))
            if ok is not None and not ef: base.append(("w", (tau[k:], ok), -1))
            for ex2 in ((1,) if ex else ((0, 1) if b == 1 else (0,))):
                for ef2 in ((1,) if ef else ((0, 1) if ok == 1 else (0,))):
                    terms = list(base)
                    if ex2 and not ex: terms.append(("fee", tau2[:g], +1))
                    if ef2 and not ef: terms.append(("fee", tau2[k:], -1))
                    u = (tau2, ex2, ef2)
                    if u not in nodes: stack.append(u)
                    edges.append((nodes[v], nid(u), terms))
    return nodes, edges, SRC, ACC


def solve(code, g, k, wmax=None, verbose=True):
    t0 = time.time()
    nodes, edges, SRC, ACC = build(code, g, k)
    wkeys, fkeys = {}, {}
    for _, _, terms in edges:
        for kind, key, _ in terms:
            d = wkeys if kind == "w" else fkeys
            if key not in d: d[key] = len(d)
    nw, nf, ny = len(wkeys), len(fkeys), len(nodes)
    nv = nw + nf + ny
    rows, cols, vals = [], [], []
    for r, (u, v, terms) in enumerate(edges):
        # y[v] - y[u] - cost <= 0
        rows += [r, r]; cols += [nw + nf + v, nw + nf + u]; vals += [1.0, -1.0]
        for kind, key, sign in terms:
            c = wkeys[key] if kind == "w" else nw + fkeys[key]
            rows.append(r); cols.append(c); vals.append(-float(sign))
    A = coo_matrix((vals, (rows, cols)), shape=(len(edges), nv)).tocsr()
    b = np.zeros(len(edges))
    bounds = [(1, wmax)] * nw + [(0, wmax)] * nf + [(None, None)] * ny
    bounds[nw + nf + SRC] = (0, 0)
    bounds[nw + nf + ACC] = (0, None)
    c = np.zeros(nv); c[:nw + nf] = 1.0
    if verbose:
        print(f"code {code} g={g} k={k}: nodes {ny}, edges {len(edges)}, weights {nw}, fees {nf}, built in {time.time()-t0:.1f}s", flush=True)
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    if verbose:
        print(f"   status {res.status} ({res.message[:60]}) in {time.time()-t0:.1f}s", flush=True)
    if res.status != 0:
        return None
    x = res.x
    return dict(w={key: x[i] for key, i in wkeys.items()}, fee={key: x[nw + i] for key, i in fkeys.items()},
                obj=res.fun, nodes=nodes, edges=edges, SRC=SRC, ACC=ACC)


if __name__ == "__main__":
    code = int(sys.argv[1]); gs = [int(a) for a in sys.argv[2].split(",")]; ks = [int(a) for a in sys.argv[3].split(",")]
    for g in gs:
        for k in ks:
            sol = solve(code, g, k)
            if sol:
                ws = sorted(set(round(v, 4) for v in sol["w"].values()))
                print("   FEASIBLE objective", round(sol["obj"], 4), "| distinct weights", ws[:20], "| max fee", round(max(sol["fee"].values()), 4), flush=True)
