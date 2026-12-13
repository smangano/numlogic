"""Check an optimal table against real integers.

For the optimal failing set at window k, build f on residues mod 2^k and count
n in [N, 2N) with V(T(n)) >= V(n), V(n) = log2(n) + f(n mod 2^k).
"""
import math, sys
from localrank import solve_exact, potential, parity_word

k = int(sys.argv[1]) if len(sys.argv) > 1 else 5
N = 1 << 20
opt, removed, _, status = solve_exact(k, extra=8)
h = potential(k, removed)                 # heights on parity words
res_of = {parity_word(r, k): r for r in range(1 << k)}
f = [0.0] * (1 << k)
for word, r in res_of.items():
    f[r] = -h[word]
mask = (1 << k) - 1
bad = 0
bad_res = {}
for n in range(N, 2 * N):
    t = (3 * n + 1) // 2 if n & 1 else n // 2
    if math.log2(t) + f[t & mask] >= math.log2(n) + f[n & mask]:
        bad += 1
        r = n & ((1 << (k + 1)) - 1)
        bad_res[r] = bad_res.get(r, 0) + 1
print(f"k={k} optimum {opt}/{1 << (k + 1)} = {opt / (1 << (k + 1)):.6f}; measured {bad / N:.6f} on [2^20, 2^21)")
print("failing residues mod 2^%d:" % (k + 1), sorted(bad_res))
print("table range: f in [%.3f, %.3f]" % (min(f), max(f)))
