"""Does every residue reach 0?  Fixed-point iteration on 'can reach 0', numpy only.
Run: python3 reach0.py 23 24 25"""
import sys, numpy as np
for k in map(int, sys.argv[1:]):
    Q = 1 << k; L = np.arange(Q, dtype=np.int64)
    Tv = lambda x: np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)
    x = Tv(L); legal0 = ~((L % 2 == 1) & (3 * L + 1 >= 2 * Q))
    s0 = (Tv(x % Q) % Q).astype(np.int32); s1 = (Tv((x + Q // 2) % Q) % Q).astype(np.int32)
    del x, L
    R = np.zeros(Q, dtype=bool); R[0] = True; n = 1; rounds = 0
    while True:
        R |= (R[s0] & legal0) | R[s1]; m = int(R.sum()); rounds += 1
        if m == n: break
        n = m
    print("k=%d: %d of %d residues reach 0 (stable after %d rounds)" % (k, n, Q, rounds))
