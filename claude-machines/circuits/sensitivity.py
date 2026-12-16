"""Average sensitivity of 'the state after k ticks is at least median wide'.

For each machine F and each N, take all x < 2^N with the top bit of a fixed
5-bit header set (x = r + 2^N * 16, r free), k = N ticks, and
f(r) = [width(F^k(x)) >= median].  Prints the total influence I(f) (the average
number of input bits whose flip changes f) next to I(majority on N bits).
A depth-d circuit of size S has I <= O(log S)^(d-1) (Boppana), so growth like
sqrt(N) rules out AC0.

usage: python3 -B sensitivity.py [NMAX]
"""
import sys
from math import comb
from machines import MACHINES, selftest
selftest()
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
print("N  I(majority)  " + "  ".join(f"I({m})" for m in ("G", "U", "H2", "CF", "T")))
for n in range(4, nmax + 1, 2):
    row = [f"{n:2d}", f"{n * comb(n - 1, (n - 1) // 2) / 2 ** (n - 1):.2f}"]
    for name in ("G", "U", "H2", "CF", "T"):
        F = MACHINES[name]
        w = []
        for r in range(1 << n):
            y = r + (16 << n)
            for _ in range(n): y = F(y)
            w.append(y.bit_length())
        med = sorted(w)[len(w) // 2]
        f = [1 if v >= med else 0 for v in w]
        tot = 0
        for i in range(n):
            b = 1 << i
            tot += sum(1 for r in range(1 << n) if f[r] != f[r ^ b])
        row.append(f"{tot / 2 ** n:.2f}")
    print("  ".join(row), flush=True)
