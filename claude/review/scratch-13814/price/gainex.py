import sys
sys.path.insert(0, "/home/user/numlogic/claude/machines")
from show import dec, step
from rem import peel, END, P, V, W
T = dec(13814, 3); F = lambda x: step(T, 3, x)
Q = (0, 1, 0, 1, 1, 1)
def G(u, q):
    # scan u from state q, drop the first output
    s = q; out = 0; i = 0
    while u or s != 2:
        b = u & 1
        nxt, o = T[s, b]
        if i > 0: out |= o << (i - 1)
        s = nxt; u >>= 1; i += 1
    return out
def first_interval(ph, u, cap=200):
    """ticks to the first lock, list of remainders, or None if an ending comes first"""
    hist = [(ph, u)]
    for t in range(1, cap):
        u = G(u, Q[ph]); ph = (ph + 1) % 6
        hist.append((ph, u))
        if u < 2 or u == END[ph]: return None
        if u % 32 in (V[ph], W[ph]): return t, hist
    return None
# sanity: G agrees with the full map
import random
for _ in range(2000):
    ph = random.randrange(6); u = random.randrange(1 << 20)
    assert F(P[ph] + 32 * u) == P[(ph + 1) % 6] + 32 * G(u, Q[ph])
best = {}
N = int(sys.argv[1]); want = int(sys.argv[2])
shown = 0
for n in range(6, N + 1):
    for u in range(1 << (n - 1), 1 << n):
        for ph in range(6):
            if u % 32 in (V[ph], W[ph]): continue
            r = first_interval(ph, u)
            if r is None: continue
            t, hist = r
            gain = hist[-1][1].bit_length() - n
            if gain >= want and shown < 6:
                shown += 1
                print(f"phase {ph} u={u} width {n}: lock after {t} ticks, gain {gain}")
                for (p, v) in hist: print(f"     phase {p} {'AB'[Q[p]]}-entry  {format(v,'b')[::-1]}")
    if shown >= 6: break
