"""Exact check of a window potential for machine 14247 (see exact_lp.py).

Reads weights as fractions, scales them to integers and checks, with
integer arithmetic only:

 1. the pipeline automaton gives Phi(w) - Phi(F^G(w)) (compared with the
    integer map on random words and on all words below 2^12);
 2. no cycle of the automaton has negative weight, and every word of width
    at least D drops by a positive amount (shortest paths, Bellman-Ford);
 3. every word of width below D whose next G ticks stay off the cycles
    drops by a positive amount (direct enumeration).

Together: Phi is a nonnegative integer that falls on every G ticks spent
off the cycles, so every orbit enters {0,1} or {15,29,58,117,30,59}.

Usage: check_potential.py CERT.json [MAXDEN]
"""
import sys, json, random
from fractions import Fraction
from math import lcm
from collections import deque
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
from claude.machines.show import dec, step
from exact_lp import build

TB = dec(14247, 3)
def F(x): return step(TB, 3, x)
CYC = {0, 1, 15, 29, 58, 117, 30, 59}

cert = json.load(open(sys.argv[1]))
K, G, D = cert['K'], cert['G'], cert['D']
MAXDEN = int(sys.argv[2]) if len(sys.argv) > 2 else None
fr = {}
for g, v in cert['weights'].items():
    f = Fraction(v) if isinstance(v, str) else Fraction(v).limit_denominator(MAXDEN or 10**6)
    if f < 0: raise SystemExit('negative weight')
    fr[g] = f
S = 1
for f in fr.values(): S = lcm(S, f.denominator)
W = {g: int(f * S) for g, f in fr.items()}
assert W.get('0' * K, 0) == 0
print(f'K={K} G={G} D={D}; {len(W)} weights, common denominator {S}, largest {max(W.values())}')

def phi(x):
    s = (format(x, 'b')[::-1] if x else '') + '0' * (2 * K)
    t = sum(W.get('<' + s[:j], 0) for j in range(1, K))
    return t + sum(W.get(s[p:p + K], 0) for p in range(len(s) - K + 1))
def drop(x):
    y = x
    for _ in range(G): y = F(y)
    return phi(x) - phi(y)

order, edges, gram = build(K, G, D)
inv = {j: g for g, j in gram.items()}
gw = [W.get(inv[j], 0) for j in range(len(gram))]
N = len(order)
succ = [[None, None] for _ in range(N)]
for u, v, p, mi, b in edges:
    succ[u][b] = (v, (gw[p] if p is not None else 0) - (gw[mi] if mi is not None else 0))
tail = [None] * N
def tail_of(u):
    path = []; x = u
    while tail[x] is None:
        v, w = succ[x][0]
        if v == x:
            assert w == 0; tail[x] = 0; break
        path.append(x); x = v
    for y in reversed(path):
        v, w = succ[y][0]; tail[y] = w + tail[v]
    return tail[u]

# 1. the automaton computes the drop
rng = random.Random(1)
tests = list(range(1 << 12)) + [rng.getrandbits(rng.randrange(13, 90)) for _ in range(3000)]
for x in tests:
    u = 0; t = 0; y = x
    while y: v, w = succ[u][y & 1]; t += w; u = v; y >>= 1
    assert t + tail_of(u) == drop(x), x
print(f'1. automaton agrees with the integer map on {len(tests)} words')

# 2. shortest paths
INF = float('inf')
d = [INF] * N; d[0] = 0
cnt = [0] * N; inq = [False] * N; q = deque([0]); inq[0] = True
while q:
    u = q.popleft(); inq[u] = False
    for v, w in succ[u]:
        if d[u] + w < d[v]:
            d[v] = d[u] + w; cnt[v] += 1
            if cnt[v] > N: raise SystemExit('2. FAIL: negative cycle')
            if not inq[v]: q.append(v); inq[v] = True
for u in range(N):                      # the labels are a certificate: recheck every edge
    for v, w in succ[u]: assert d[v] <= d[u] + w
worst = None
for u, nd in enumerate(order):
    if nd[0] == D and nd[2][-1] == 1:
        val = d[u] + tail_of(u)
        if worst is None or val < worst: worst = val
print(f'2. {N} nodes, no negative cycle; least drop over words of width >= {D}: {worst}/{S}')
if worst <= 0: raise SystemExit('2. FAIL')

# 3. short words
least = None; n = 0
for x in range(1 << (D - 1)):
    y = x; ok = True
    for _ in range(G + 1):
        if y in CYC: ok = False; break
        y = F(y)
    if not ok: continue
    n += 1; v = drop(x)
    if least is None or v < least: least = v
    if v <= 0: raise SystemExit(f'3. FAIL at {x}')
print(f'3. {n} words of width < {D} off the cycles; least drop {least}/{S}')
print('PASS')
