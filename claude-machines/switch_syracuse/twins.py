"""twins.py - how two walks merge, step by step.

Two walks leave the same state with different free letters and then receive the same free letters.  They merge
after k/2 pairs exactly when their forced letters agree at each of those pairs (the differing letter then leaves
the window).  This estimates

    p_i = P(forced letters agree at pair i | they agreed at pairs 1 .. i-1),      i = 1 .. k/2,

from random starts in the component of 0 (a burn-in walk of 3k pairs from 0).  If the forced letter behaved like
a fair coin, every p_i would be 1/2 and the merge probability would be 2^(-k/2).  Pairs where the shared letter
is forbidden by the guard for either walk are dropped.

  python3 -B twins.py K LOG2_SAMPLES [SEED]         (K <= 38 so that T^K stays inside 64 bits)
"""
import sys
import numpy as np

def T(x): return np.where(x & 1 == 0, x >> 1, (3 * x + 1) >> 1)
def Tn(x, n):
    for _ in range(n): x = T(x)
    return x

def pair(x, beta, k, Q):
    """One pair from x whose free letter is beta.  Returns (new state, forced letter, legal)."""
    t = T(x)
    b0 = Tn(t % Q, k - 1) & 1                 # free letter produced by control 0
    a = beta ^ b0
    legal = ~((a == 0) & (x & 1 == 1) & (3 * x + 1 >= 2 * Q))
    M = (t + a * (Q >> 1)) % Q
    h = Tn(M, k - 1)
    assert ((h & 1) == beta).all()
    h = T(h)
    return T(M) % Q, h & 1, legal

def run(k, logn, seed=1):
    rng = np.random.default_rng(seed); Q = np.int64(1) << k; n = 1 << logn
    x = np.zeros(n, np.int64)
    for _ in range(3 * k):                    # burn-in by random controls; letters are not needed here
        c = rng.integers(0, 2, n, dtype=np.int64)
        c = np.where((x & 1 == 1) & (3 * x + 1 >= 2 * Q), 1, c)
        x = T((T(x) + c * (Q >> 1)) % Q) % Q
    y0, _, ok0 = pair(x, np.zeros(n, np.int64), k, Q); y1, _, ok1 = pair(x, np.ones(n, np.int64), k, Q)
    keep = ok0 & ok1; a, b = y0[keep], y1[keep]
    rows = []; prod = 1.0
    for i in range(1, k // 2 + 1):
        beta = rng.integers(0, 2, len(a), dtype=np.int64)
        a2, ua, oka = pair(a, beta, k, Q); b2, ub, okb = pair(b, beta, k, Q)
        ok = oka & okb; agree = ok & (ua == ub)
        tot = int(ok.sum()); ag = int(agree.sum())
        if tot < 200: break
        p = ag / tot; prod *= p; rows.append((i, tot, p))
        a, b = a2[agree], b2[agree]
    if len(rows) == k // 2: assert (a == b).all()
    return rows, prod

if __name__ == "__main__":
    k = int(sys.argv[1]); rows, prod = run(k, int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    print("k=%d" % k)
    for i, tot, p in rows: print("  pair %2d  from the end %2d  pairs tested %9d  p = %.4f  +- %.4f" % (i, k // 2 - i, tot, p, 0.5 / tot ** 0.5))
    if len(rows) == k // 2: print("  merge probability * 2^(k/2) = %.3f" % (prod * 2 ** (k // 2)))
