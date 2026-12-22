"""Gated projections for the 12 open machines (board 2026-12-22 22:17 UTC).
For each open c, k <= 3 and residue r mod 2^k: is the class closed under
one tick, and does deleting the k low bits there give another three-state
scanner d?  Sample test on class members below 2^12, then below 2^16."""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

OPEN = (1494, 13814, 13815, 14031, 14247, 40338, 40374, 1611, 11286, 20358, 23643, 28724)


def tick(T, x):
    """Fixed flush of 20 zeros; agrees with step() whenever the tail is silent."""
    q, v = 0, 0
    for i in range(x.bit_length() + 20):
        q, o = T[q, (x >> i) & 1]; v |= o << i
    return v >> 1


TABLES = {d: dec(d, 3) for d in range(6**6)}
for c in (tuple(map(int, sys.argv[1:])) or OPEN):
    T = TABLES[c]
    for k in (1, 2, 3):
        for r in range(1 << k):
            xs = [(y << k) | r for y in range(1 << 12)]
            fx = [step(T, 3, x) for x in xs]
            if any(f & ((1 << k) - 1) != r for f in fx): continue
            g = [f >> k for f in fx]
            hits = []
            for d, U in TABLES.items():
                if all(tick(U, y) == g[y] for y in (0, 1, 2, 3, 5, 6, 11, 12, 37)) and \
                   all(tick(U, y) == g[y] for y in range(1 << 12)):
                    hits.append(d)
            print(c, "class", r, "mod", 1 << k, "closed; quotient scanners:", hits[:8], flush=True)
    for k in (1, 2, 3):
        g = [step(T, 3, y << k) >> k for y in range(1 << 12)]
        if any(step(T, 3, (y << k) | r) >> k != g[y] for y in range(1 << 10) for r in range(1 << k)): continue
        hits = [d for d, U in TABLES.items()
                if all(tick(U, y) == g[y] for y in (0, 1, 2, 3, 5, 6, 11, 12, 37))
                and all(tick(U, y) == g[y] for y in range(1 << 12))]
        print(c, "deleting", k, "low bits commutes with the tick; quotient scanners:", hits[:8], flush=True)
