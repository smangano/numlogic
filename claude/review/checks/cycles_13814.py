"""Independent check of the six-cycle classification for 13814 (PR 48,
board 2026-12-23 02:45 UTC): the recipe against brute force."""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(13814, 3)
F = lambda x: step(T, 3, x)
rot = lambda y, k: y[k:] + y[:k]                      # left rotation by k
TAILS = ((0, 1, 1, 0, 0, 0), (1, 0, 0, 1, 1, 1), (3, 5, 11, 13, 3, 3))
E1 = lambda y: tuple(a + 32 * b for a, b in zip((23, 9, 21, 26, 29, 11), rot(y, 2)))
E2 = lambda y: tuple(a + 32 * b for a, b in zip((15, 21, 27, 29, 11, 23), rot(y, 3)))
OUT = lambda y: tuple(a + 32 * b for a, b in zip((29, 10, 23, 9, 20, 27), y))

K = 8
level = {0: [(t, i == 2) for i, t in enumerate(TAILS)]}
for k in range(1, K + 1):
    level[k] = [(e(y), third) for y, third in level[k - 1] for e in (E1, E2)]

bad = 0; values = set(); cycles = set(); bywidth = {}
for k in range(K + 1):
    for y, third in level[k]:
        c = OUT(y)
        if any(F(c[i]) != c[(i + 1) % 6] for i in range(6)): bad += 1
        if len(set(c)) != 6: bad += 1
        values |= set(c); cyc = frozenset(c)
        if cyc not in cycles:
            cycles.add(cyc); w = max(v.bit_length() for v in c)
            bywidth[w] = bywidth.get(w, 0) + 1
print("recipe tuples that are not six-cycles of F (levels 0 to %d):" % K, bad)
print("distinct cycles by maximum width:", dict(sorted(bywidth.items())))
print("predicted: width 6+5k has 2^(k+1), width 9+5k has 2^k")

N = 1 << 22
fix = set()
for x in range(N):
    y = x
    for _ in range(6): y = F(y)
    if y == x: fix.add(x)
rec = {v for v in values if v < N} | {0, 1}
print("fixed points of F^6 below 2^22:", len(fix), "| recipe values below 2^22 with 0 and 1:", len(rec),
      "| only brute force:", sorted(fix - rec)[:5], "| only recipe:", sorted(rec - fix)[:5])
print("least periods among brute-force fixed points:",
      sorted({next(j for j in range(1, 7) if (lambda z: [z := F(z) for _ in range(j)][-1])(x) == x) for x in fix}))
