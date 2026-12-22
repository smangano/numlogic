"""Exhaustive search for a priced automaton whose total price never rises.

Certificate.  A DFA A with n states read low bit first on the shortest
binary word of x, a price p[s][b] >= 1 for reading bit b in state s, and an
end charge e[s] >= 0 for the state after the top bit.
    P(x) = sum of prices + end charge.
Claim:  P(F^g(x)) <= P(x) for every natural x.
Then every orbit stays among the numbers with at most max P(first g values)
bits, so it repeats.  This is the weighted form of the Busy Beaver
finite-automata-reduction certificates (WFAR), and a deterministic tropical
matrix interpretation in the sense of Waldmann.

Search.  For every DFA shape (one per isomorphism class) the prices are the
unknowns of a linear program: one potential per node of the product of
(g scanners in series, A on x, A on F^g(x)), and one inequality per edge.
The program is feasible iff prices exist for that shape, for all inputs of
all lengths.  A cheap sample program on small x is tried first.

Usage:  wdfa.py CODE N G [PREFIX_LEN WORKERS]
Prints one line per certificate found and a final DONE line with counts.
"""
import sys, json, time, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from mach import rows_of, tick, iterate, comp_init, comp_step, canonical_dfas

SAMPLE_BITS = 9


def sample_table(rows, g):
    xs = list(range(1, 1 << SAMPLE_BITS))
    ys = [iterate(rows, x, g) for x in xs]
    return xs, ys


def counts(f, n, x):
    """Vector of length 3n: uses of (s,b), then end-state indicator."""
    v = [0] * (3 * n)
    s = 0
    for i in range(x.bit_length()):
        b = (x >> i) & 1
        v[2 * s + b] += 1
        s = f[2 * s + b]
    v[2 * n + s] += 1
    return v


def prefilter(f, n, sample):
    xs, ys = sample
    return _pre(f, n, xs[:48], ys[:48]) and _pre(f, n, xs, ys)


def _pre(f, n, xs, ys):
    rowsset = set()
    cache = {}
    def c(x):
        r = cache.get(x)
        if r is None:
            r = cache[x] = counts(f, n, x)
        return r
    for x, y in zip(xs, ys):
        a, b = c(y), c(x)
        d = tuple(i - j for i, j in zip(a, b))
        if any(d):
            if all(k >= 0 for k in d) and any(d[:2 * n]):
                return False            # image price exceeds source for any prices
            rowsset.add(d)
    if not rowsset:
        return True
    A = np.array(sorted(rowsset), dtype=float)
    res = linprog(np.zeros(3 * n), A_ub=A, b_ub=np.zeros(len(A)),
                  bounds=[(1, None)] * (2 * n) + [(0, None)] * n, method="highs")
    return res.status == 0


def product(rows, f, n, g):
    """Reachable product graph.  Returns node count, edges and accept list.
    An edge is (u, v, coeffs) with coeffs a dict over the 3n price variables
    (weight = image price - source price)."""
    Z = 3 * g
    index = {}
    edges = []
    def node(k):
        i = index.get(k)
        if i is None:
            i = index[k] = len(index)
            todo.append(k)
        return i
    todo = []
    src = node("src")
    cs0 = comp_init(g)
    for sm in (0, 1):
        for tm in (0, 1):
            co = {}
            if sm:
                co[2 * n + 0] = co.get(2 * n, 0) - 1
            if tm:
                co[2 * n + 0] = co.get(2 * n, 0) + 1
            edges.append((src, node((cs0, 0, sm, 0, tm, 0)), co))
    accept = []
    while todo:
        k = todo.pop()
        if k == "src":
            continue
        u = index[k]
        cs, s, sm, t, tm, z = k
        if sm and tm and z == Z:
            accept.append(u)
        for b in (0, 1):
            if sm and b:
                continue
            cs2, o = comp_step(rows, cs, b)
            if o is not None and tm and o:
                continue
            # source side options
            if sm:
                sopts = [(0, 1, min(z + 1, Z), {})]
            else:
                s2 = f[2 * s + b]
                sopts = [(s2, 0, 0, {2 * s + b: -1})]
                if b:
                    sopts.append((0, 1, 0, {2 * s + b: -1, 2 * n + s2: -1}))
            if o is None or tm:
                topts = [(t, tm, {})]
            else:
                t2 = f[2 * t + o]
                topts = [(t2, 0, {2 * t + o: 1})]
                if o:
                    topts.append((0, 1, {2 * t + o: 1, 2 * n + t2: 1}))
            for (s2, sm2, z2, c1) in sopts:
                for (t2, tm2, c2) in topts:
                    co = dict(c1)
                    for kk, vv in c2.items():
                        co[kk] = co.get(kk, 0) + vv
                    edges.append((u, node((cs2, s2, sm2, t2, tm2, z2)), co))
    # keep only nodes from which an accepting node can be reached
    back = {}
    for (u, v, co) in edges:
        back.setdefault(v, []).append(u)
    live = set(accept)
    stack = list(accept)
    while stack:
        v = stack.pop()
        for u in back.get(v, ()):
            if u not in live:
                live.add(u); stack.append(u)
    edges = [e for e in edges if e[0] in live and e[1] in live]
    return len(index), edges, accept


def solve(rows, f, n, g):
    """Return (p, e) as floats if prices exist for shape f, else None."""
    N, edges, accept = product(rows, f, n, g)
    nv = 3 * n + N
    ri, ci, va = [], [], []
    r = 0
    for (u, v, co) in edges:          # phi[u] + w - phi[v] <= 0
        if u == v:
            if not co:
                continue
        else:
            ri += [r, r]; ci += [3 * n + u, 3 * n + v]; va += [1.0, -1.0]
        for k, c in co.items():
            if c:
                ri.append(r); ci.append(k); va.append(float(c))
        r += 1
    A = coo_matrix((va, (ri, ci)), shape=(r, nv)).tocsr()
    bounds = [(1, None)] * (2 * n) + [(0, None)] * n + [(None, None)] * N
    bounds[3 * n + 0] = (0, 0)
    for a in accept:
        bounds[3 * n + a] = (None, 0)
    cost = np.zeros(nv); cost[:3 * n] = 1.0
    res = linprog(cost, A_ub=A, b_ub=np.zeros(r), bounds=bounds, method="highs")
    if res.status != 0:
        return None
    return [float(v) for v in res.x[:3 * n]]


def work(args):
    code, n, g, prefix = args
    rows = rows_of(code)
    sample = sample_table(rows, g)
    tried = passed = 0
    found = []
    for f in canonical_dfas(n, prefix):
        tried += 1
        if not prefilter(f, n, sample):
            continue
        passed += 1
        sol = solve(rows, f, n, g)
        if sol is not None:
            found.append((f, sol))
    return tried, passed, found


def main():
    code, n, g = map(int, sys.argv[1:4])
    plen = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    workers = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    plen = min(plen, 2 * n)
    prefixes = [()] if plen == 0 else sorted(
        {f[:plen] for f in canonical_dfas_prefixes(n, plen)})
    jobs = [(code, n, g, p) for p in prefixes]
    t0 = time.time()
    tried = passed = 0
    nfound = 0
    if workers > 1:
        import multiprocessing as mp
        pool = mp.Pool(workers)
        it = pool.imap_unordered(work, jobs, chunksize=1)
    else:
        it = map(work, jobs)
    for a, b, found in it:
        tried += a; passed += b
        for f, sol in found:
            nfound += 1
            if nfound <= 6:
                print("FOUND", json.dumps({"code": code, "n": n, "g": g, "dfa": f,
                                           "sol": [round(v, 6) for v in sol]}), flush=True)
    print(f"DONE code={code} n={n} g={g} shapes={tried} sample_pass={passed} "
          f"found={nfound} seconds={time.time()-t0:.0f}", flush=True)


def canonical_dfas_prefixes(n, plen):
    """Valid prefixes of length plen (enumerated without completing them)."""
    out = []
    f = []
    def rec(i, top):
        if i == plen:
            out.append(tuple(f)); return
        if i // 2 > top:
            return
        for tgt in range(min(top + 1, n - 1) + 1):
            f.append(tgt); rec(i + 1, max(top, tgt)); f.pop()
    rec(0, 0)
    return out


if __name__ == "__main__":
    main()
