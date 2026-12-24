"""Worst entry delay of 13815 and 40374 by width, and seeds that reach the sharp deadline at large widths.

Run from the repository root:
    python3 -B claude/review/checks/pair_width_classes.py            (about 40 s)
    python3 -B claude/review/checks/pair_width_classes.py sweep      (adds the sparse-seed sweep, about 4 min)

mu(x) is the first tick at which the orbit of x is on a cycle; n is the bit length of the seed.
Finite checks only.  Nothing here proves a deadline.
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

BITS = 21
PATTERN = {13815: (9, {1: 3, 2: 2, 3: 2, 0: 1}), 40374: (7, {1: 4, 3: 4, 0: 3, 2: 2})}   # from which width, value by n mod 4
SPARSE = {13815: {25: 10, 29: 37, 33: 9, 37: 24, 41: 36, 45: 18, 401: 24},              # width: r, seed 2^(n-1) + r
          40374: {23: 4, 27: 60, 31: 14, 35: 10, 39: 8, 43: 12, 47: 28, 399: 8}}
C = {13815: 3, 40374: 4}

def entry(F, x):
    seen = {}; i = 0
    while x not in seen:
        seen[x] = i; x = F(x); i += 1
    return seen[x]

for code in (13815, 40374):
    T = dec(code, 3); F = lambda x: step(T, 3, x)
    start, pat = PATTERN[code]; c = C[code]
    mu = {}; worst = {}; count = {}
    for s in range(1, 1 << BITS):
        path = []; x = s
        while x not in mu and x not in path:
            path.append(x); x = F(x)
        if x not in mu:
            i = path.index(x)
            for y in path[i:]: mu[y] = 0
            path = path[:i]
        m = mu[x]
        for y in reversed(path):
            m += 1; mu[y] = m
        n = s.bit_length(); e = mu[s] - n
        if e > worst.get(n, -99): worst[n] = e; count[n] = 0
        if e == worst[n]: count[n] += 1
    assert all(worst[n] == pat[n % 4] for n in range(start, BITS + 1)) and max(worst.values()) == c
    print(f"{code}: every seed below 2^{BITS}: largest mu - n by width {start}..{BITS}: {[worst[n] for n in range(start, BITS + 1)]}")
    print(f"       it depends only on n mod 4 from width {start}: {pat}; seeds attaining the class maximum by width: "
          f"{[count[n] for n in range(start, BITS + 1)]}")
    for n, r in SPARSE[code].items():
        assert entry(F, (1 << (n - 1)) + r) == n + c, (n, r)
    print(f"       the sharp deadline n + {c} is attained by 2^(n-1) + r at (width: r) {SPARSE[code]}")
    if code == 13815:
        assert all(entry(F, (1 << (n - 1)) + 1) == n + 1 for n in range(12, 401, 4))
        print("       the seed 2^(n-1) + 1 enters at tick n + 1 for every n = 0 mod 4 from 12 to 400")
    # for a fixed low part r the delay mu - n is a periodic function of the width
    for r, period in {13815: ((1, 4), (8, 52), (10, 52), (24, 52)), 40374: ((4, 36), (8, 36), (14, 36))}[code]:
        d = [entry(F, (1 << (n - 1)) + r) - n for n in range(40, 261)]
        assert all(d[i] == d[i + period] for i in range(len(d) - period)) and max(d) <= c
        assert not any(all(d[i] == d[i + p] for i in range(len(d) - p)) for p in range(1, period))
        print(f"       r = {r}: mu(2^(n-1) + r) - n has least period {period} in n for n = 40..260, maximum {max(d)}")
    if len(sys.argv) > 1:
        rows = []
        for n in list(range(22, 49)) + [64, 100]:
            best = max(entry(F, (1 << (n - 1)) + r) - n for r in range(1, 1024))
            assert best <= pat[n % 4]
            rows.append((n, best))
        print(f"       seeds 2^(n-1) + r with r below 1024: largest mu - n by width, never above the pattern: {rows}")
