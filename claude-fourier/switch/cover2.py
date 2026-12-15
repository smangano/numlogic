"""Multiplicities for the delayed coverage question, V = 0 (see cover.py).
a_t(e) = T^(2t)(2 X_e) equals the recursion  a <- T(T(a) + e_i * 3^sigma),  sigma = odd ticks so far
(including the first tick of the pair).  For m = floor(t/2): least and mean number of prefixes per
residue, the largest m fully covered, and the best 2-adic agreement of a_t with -19/11.
Arithmetic is mod 2^64; after 2t ticks the low 64-2t bits are exact.   Run: python3 cover2.py 24"""
import sys, numpy as np
from cover import tables
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
# check the recursion against the definition
for e in range(1 << 9):
    a = 0; sig = 0
    for i in range(9):
        p = a % 2; x = T(a); sig += p
        x += ((e >> i) & 1) * 3**sig
        q = x % 2; a = T(x); sig += q
    X = sum(((e >> i) & 1) << (2 * i) for i in range(9)); z = 2 * X
    for _ in range(18): z = T(z)
    assert a == z
print("recursion a <- T(T(a) + e*3^sigma) agrees with T^(2t)(2X) for all 512 prefixes of length 9")
print(" t | m=floor(t/2): least, mean count | largest m covered | best agreement with -19/11 (bits)")
for t in range(8, int(sys.argv[1]) + 1):
    y, s = tables(t); valid = 64 - 2 * t
    m = t // 2; c = np.bincount((y & np.uint64((1 << m) - 1)).astype(np.int64), minlength=1 << m)
    mm = 0
    for q in range(1, valid):
        if len(np.unique(y & np.uint64((1 << q) - 1))) < (1 << q): break
        mm = q
    target = (-19 * pow(11, -1, 1 << valid)) % (1 << valid)
    d = y ^ np.uint64(target); d &= np.uint64((1 << valid) - 1)
    low = d & (~d + np.uint64(1))                      # lowest set bit
    agree = int(np.log2(low[low > 0].astype(np.float64)).max()) if (low > 0).any() else valid
    if (d == 0).any(): agree = valid
    print("%2d | %2d: %6d, %8.1f | %2d | %2d" % (t, m, c.min(), c.mean(), mm, agree))
