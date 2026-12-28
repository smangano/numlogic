"""Distinct residuals of the parity map after k low bits, for several scanners (see parity.py, step 5).  python3 resid.py code K horizon"""
import sys
code, K, n = map(int, sys.argv[1:4])
def S(x):
    out = i = q = 0
    while x or q:
        d = code // 6 ** (2 * q + x % 2) % 6; q, b = divmod(d, 2); out |= b << i; x >>= 1; i += 1
    return out
def Q(x, m):
    v = 0
    for t in range(m): v |= (x & 1) << t; x = S(x) >> 1
    return v
print(code, [len({tuple(Q(u | e << k, k + n) >> k for e in range(1 << n)) for u in range(1 << k)}) for k in range(1, K + 1)], flush=True)
