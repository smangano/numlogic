"""Exact search for a window potential on machine 14247.

Potential of a word w (low cell first, followed by zeros for ever):

    Phi(w) = sum over j < K of c['<' + first j cells]
           + sum over all windows of K consecutive cells of c[window],

with c >= 0 and c[all zeros] = 0.  Wanted: Phi(w) - Phi(F^G(w)) >= 1 for
every word of width >= D, and for every shorter word whose next G ticks
stay off the two cycles.

G ticks on a stream of cells are one finite automaton: G copies of the
scanner in a pipeline, each started in A one cell after the one below and
with its first output dropped.  A node is (cells read, capped at D; scanner
states; last K-1 cells read; last K-1 cells written).  Reading a cell adds
the weight of the window just completed on the input and subtracts the one
just completed on the output.  The drop for w is the weight of the path
that reads w and then zeros.

"Every path of width >= D weighs at least 1" is linear in the weights c
together with one number pi per node (a lower bound for all paths into the
node):  pi[v] <= pi[u] + weight(u -> v),  pi[start] = 0,  and
pi[u] + tail(u) >= 1 at every node u reached by a 1 after at least D cells,
where tail(u) is the weight of the zero path out of u.  So one LP decides
the whole family: infeasible means no such potential exists, feasible
gives a potential and its certificate pi.

Usage: exact_lp.py K G [OUT.json]       (D = max(20, G + K))
"""
import sys, time, json
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

T = {(0, 0): (1, 1), (0, 1): (2, 0), (1, 0): (2, 1), (1, 1): (2, 1), (2, 0): (2, 0), (2, 1): (0, 1)}
CYC = {0, 1, 15, 29, 58, 117, 30, 59}

def build(K, G, D):
    """Nodes, edges (u, v, +gram or None, -gram or None) and the gram index."""
    gram = {}
    def gi(s): return gram.setdefault(s, len(gram))
    def step(node, b):
        m, st, iw, ow, no = node            # no = cells written so far, capped at K
        x = b; new = []
        for q in st:
            q2, o = T[q, x]; new.append(q2); x = o
        plus = minus = None
        iw2 = iw + (b,)
        s = ''.join(map(str, iw2))
        plus = gi('<' + s) if (m + 1 < K and m < D) else gi(s[-K:])
        if m + 1 < K and m < D: pass
        iw2 = iw2[-(K - 1):]
        ow2, no2 = ow, no
        if len(st) < G: new.append(T[0, x][0])
        else:
            o2 = ow + (x,); s = ''.join(map(str, o2))
            minus = gi('<' + s) if no + 1 < K else gi(s[-K:])
            ow2 = o2[-(K - 1):]; no2 = min(no + 1, K)
        return (min(m + 1, D), tuple(new), iw2, ow2, no2), plus, minus
    start = (0, (), (), (), 0)
    ids = {start: 0}; order = [start]; edges = []
    i = 0
    while i < len(order):
        nd = order[i]
        for b in (0, 1):
            n2, p, mi = step(nd, b)
            if n2 not in ids: ids[n2] = len(order); order.append(n2)
            edges.append((i, ids[n2], p, mi, b))
        i += 1
    return order, edges, gram

def main():
    K, G = int(sys.argv[1]), int(sys.argv[2]); OUT = sys.argv[3] if len(sys.argv) > 3 else None
    D = max(20, G + K); t0 = time.time()
    order, edges, gram = build(K, G, D)
    N, M = len(order), len(gram)
    zero = gram.get('0' * K)
    print(f'K={K} G={G} D={D}: {N} nodes, {len(edges)} edges, {M} weights', flush=True)
    # zero successor and tail coefficients
    zs = {}; zw = {}
    for u, v, p, mi, b in edges:
        if b == 0: zs[u] = v; zw[u] = (p, mi)
    tail = {}
    def tail_of(u):
        path = []; x = u
        while x not in tail:
            if zs[x] == x: tail[x] = {}; break
            path.append(x); x = zs[x]
        for y in reversed(path):
            d = dict(tail[zs[y]]); p, mi = zw[y]
            if p is not None: d[p] = d.get(p, 0) + 1
            if mi is not None: d[mi] = d.get(mi, 0) - 1
            tail[y] = d
        return tail[u]
    # variables: c[0..M-1], pi[0..N-1]
    ri, ci, vi, rhs = [], [], [], []
    r = 0
    for u, v, p, mi, b in edges:
        if u == v and p == mi: continue
        cf = {}
        cf[M + v] = cf.get(M + v, 0) + 1; cf[M + u] = cf.get(M + u, 0) - 1
        if p is not None: cf[p] = cf.get(p, 0) - 1
        if mi is not None: cf[mi] = cf.get(mi, 0) + 1
        for j, c in cf.items():
            if c: ri.append(r); ci.append(j); vi.append(c)
        rhs.append(0); r += 1
    checks = 0
    for u, nd in enumerate(order):
        if nd[0] == D and nd[2] and nd[2][-1] == 1:
            ri.append(r); ci.append(M + u); vi.append(-1)
            for j, c in tail_of(u).items():
                if c: ri.append(r); ci.append(j); vi.append(-c)
            rhs.append(-1); r += 1; checks += 1
    base_rows = r
    # short words (width < D): rows are added only when violated
    words = []
    for x in range(1 << (D - 1)):
        y = x; ok = True
        for _ in range(G + 1):
            if y in CYC: ok = False; break
            y = F(y)
        if not ok: continue
        d = phi_row(x, K, gram)
        for j, c in phi_row(FG(x, G), K, gram).items(): d[j] = d.get(j, 0) - c
        words.append((x, d))
    print(f'{base_rows} constraints ({checks} end checks) and {len(words)} short words to test, '
          f'built in {time.time() - t0:.0f}s', flush=True)
    bounds = [(0, None)] * M + [(None, None)] * N
    if zero is not None: bounds[zero] = (0, 0)
    bounds[M] = (0, 0)
    cost = np.concatenate([np.ones(M), np.zeros(N)])
    added = set()
    for x, d in words[:2000]:
        added.add(x)
        for j, c in d.items():
            if c: ri.append(r); ci.append(j); vi.append(-c)
        rhs.append(-1); r += 1
    for rnd in range(200):
        A = csr_matrix((vi, (ri, ci)), shape=(r, M + N))
        res = linprog(cost, A_ub=A, b_ub=np.array(rhs, float), bounds=bounds, method='highs')
        print(f'round {rnd}: {r} constraints: {res.message}  total {time.time() - t0:.0f}s', flush=True)
        if res.status != 0: return
        c = res.x[:M]; new = 0
        for x, d in words:
            if x in added: continue
            if sum(k * c[j] for j, k in d.items()) < 1 - 1e-7:
                added.add(x); new += 1
                for j, k in d.items():
                    if k: ri.append(r); ci.append(j); vi.append(-k)
                rhs.append(-1); r += 1
        print(f'   short words violated: {new}', flush=True)
        if new == 0: break
    inv = {j: g for g, j in gram.items()}
    w = {inv[j]: float(res.x[j]) for j in range(M) if res.x[j] > 1e-9}
    print(f'feasible: {len(w)} nonzero weights, sum {res.x[:M].sum():.2f}, max {res.x[:M].max():.2f}')
    if OUT:
        json.dump({'K': K, 'G': G, 'D': D, 'weights': w, 'pi': [float(v) for v in res.x[M:]]},
                  open(OUT, 'w'))

def F(x):
    from blocks_14247 import Fb
    return Fb(x)
def FG(x, G):
    for _ in range(G): x = F(x)
    return x
def phi_row(x, K, gram):
    s = (format(x, 'b')[::-1] if x else '')
    s = s + '0' * (2 * K)
    d = {}
    for j in range(1, K):
        g = gram['<' + s[:j]]; d[g] = d.get(g, 0) + 1
    for p in range(len(s) - K + 1):
        g = gram.get(s[p:p + K])
        if s[p:p + K] == '0' * K: continue
        d[g] = d.get(g, 0) + 1
    return d

if __name__ == '__main__': main()
