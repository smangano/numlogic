"""The search of exact_lp.py by counterexamples: a small LP over the window
weights only, and the pipeline automaton as the oracle.  Each round the
oracle finds, for every path length up to LMAX, the word with the smallest
drop (layered shortest paths), and all short words are enumerated.  Ends
when the oracle finds nothing; check the result with check_potential.py.

Usage: cegis_exact.py K G ROUNDS OUT.json [LMAX=120]
"""
import sys, time, json
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from exact_lp import build, phi_row, F, FG, CYC

K, G, ROUNDS = map(int, sys.argv[1:4]); OUT = sys.argv[4]
LMAX = int(sys.argv[5]) if len(sys.argv) > 5 else 120
D = max(20, G + K); t0 = time.time()
order, edges, gram = build(K, G, D)
N, M = len(order), len(gram)
E = len(edges)
eu = np.array([e[0] for e in edges]); ev = np.array([e[1] for e in edges])
ep = np.array([e[2] if e[2] is not None else M for e in edges])
em = np.array([e[3] if e[3] is not None else M for e in edges])
eb = np.array([e[4] for e in edges])
zs = np.zeros(N, int); zi = np.zeros(N, int)
for i, e in enumerate(edges):
    if e[4] == 0: zs[e[0]] = e[1]; zi[e[0]] = i
check = np.array([nd[0] == D and nd[2][-1] == 1 for nd in order])
print(f'K={K} G={G} D={D}: {N} nodes, {M} weights, built in {time.time() - t0:.0f}s', flush=True)

rows = {}
def add(x):
    if x in rows: return False
    y = x
    if x < (1 << (D - 1)):
        for _ in range(G + 1):
            if y in CYC: return False
            y = F(y)
    d = phi_row(x, K, gram)
    for j, c in phi_row(FG(x, G), K, gram).items(): d[j] = d.get(j, 0) - c
    rows[x] = d; return True
short = []
for x in range(1 << (D - 1)):
    y = x; ok = True
    for _ in range(G + 1):
        if y in CYC: ok = False; break
        y = F(y)
    if ok:
        d = phi_row(x, K, gram)
        for j, c in phi_row(FG(x, G), K, gram).items(): d[j] = d.get(j, 0) - c
        short.append((x, d))
print(f'{len(short)} short words, {time.time() - t0:.0f}s', flush=True)
for x, d in short[:3000]: rows[x] = d
zero = gram['0' * K]

for rnd in range(ROUNDS):
    xs = list(rows); ri, ci, vi = [], [], []
    for i, x in enumerate(xs):
        for j, c in rows[x].items():
            if c: ri.append(i); ci.append(j); vi.append(-c)
    A = csr_matrix((vi, (ri, ci)), shape=(len(xs), M))
    bnd = [(0, None)] * M; bnd[zero] = (0, 0)
    res = linprog(np.ones(M), A_ub=A, b_ub=-np.ones(len(xs)), bounds=bnd, method='highs')
    if res.status != 0:
        print(f'round {rnd}: {len(xs)} constraints: INFEASIBLE', flush=True)
        json.dump([x for x in xs if x >= (1 << (D - 1))], open(OUT + '.core', 'w')); break
    c = np.append(res.x, 0.0)
    w = c[ep] - c[em]
    # tails
    tail = np.zeros(N); wz = w[zi]
    cur = np.arange(N); 
    for _ in range(4 * G + 4 * K + 8):
        tail += wz[cur]; cur = zs[cur]
    # layered shortest paths with predecessors
    d = np.full(N, np.inf); d[0] = 0.0
    preds = []; found = []
    for L in range(1, LMAX + 1):
        cand = d[eu] + w
        o = np.argsort(-cand, kind='stable')
        dn = np.full(N, np.inf); pe = np.full(N, -1)
        dn[ev[o]] = cand[o]; pe[ev[o]] = o
        preds.append(pe); d = dn
        val = np.where(check, d + tail, np.inf)
        u = int(np.argmin(val))
        if val[u] < 1 - 1e-7: found.append((L, u, float(val[u])))
    new = 0; worst = 0.0; longs = []
    for L, u, v in found:
        bits = []
        for l in range(L - 1, -1, -1):
            e = preds[l][u]; bits.append(int(eb[e])); u = int(eu[e])
        x = int(''.join(map(str, bits)), 2)          # bits were collected high cell first
        new += add(x); worst = min(worst, v - 1); longs.append(x)
    snew = 0
    for x, dd in short:
        if x not in rows and sum(k * res.x[j] for j, k in dd.items()) < 1 - 1e-7:
            rows[x] = dd; snew += 1
    print(f'round {rnd}: {len(xs)} constraints, sum {res.x.sum():.2f}, max {res.x.max():.2f}; '
          f'long counterexamples {new} (worst {worst:.3f}), short {snew}; {time.time() - t0:.0f}s', flush=True)
    inv = {j: g for g, j in gram.items()}
    json.dump({'K': K, 'G': G, 'D': D, 'round': rnd, 'open': new + snew,
               'weights': {inv[j]: float(res.x[j]) for j in range(M) if res.x[j] > 1e-9}}, open(OUT, 'w'))
    json.dump(longs, open(OUT + '.words', 'w'))
    if new + snew == 0:
        print('oracle found nothing up to length', LMAX, flush=True); break
