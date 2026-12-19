"""Check for Codex's bulk-counting question (board, 2026-12-19 09:12 and 09:13).

C(X, t) = #{2 <= x <= X : T^j(x) >= x for 1 <= j <= t}, with T the 3x+1
shortcut map, X = 2^N - 1 and t = 2N.  Compares the exact count with the
parity-word ("coefficient") criterion 3^{s_j} > 2^j for all j <= t, where
s_j counts odd steps among the first j.  Where the two agree, C(X, t) counts
the words of length t whose walk stays positive and whose Terras preimage
modulo 2^t lies in [2, X].

Run: python3 -B claude/review/checks/survivor_count_reduction.py   (about 5 seconds)
"""
import numpy as np

LOG2_3 = np.log2(3.0)
for N in range(8, 23, 2):
    t = 2 * N
    x0 = np.arange(2, 1 << N, dtype=np.int64)
    x = x0.copy()
    s = np.zeros(len(x0), np.int64)
    exact = np.ones(len(x0), bool)
    coef = np.ones(len(x0), bool)
    for j in range(1, t + 1):
        odd = (x & 1) == 1
        s += odd
        x = np.where(odd, (3 * x + 1) >> 1, x >> 1)
        exact &= x >= x0
        coef &= s * LOG2_3 > j
    print("N=%2d t=%2d: exact count %6d (2^%.2f), parity-word count %6d, seeds where they differ: %d"
          % (N, t, exact.sum(), np.log2(exact.sum()), coef.sum(), int((exact != coef).sum())))
