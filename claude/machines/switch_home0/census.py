"""census.py - the F = 0 states of the low pair graph and the rule that keeps F = 0 (notes/switch-one.md).

F = 0 at even width k = 2r: parities P_0, P_2, ..., P_{2r-2} of the ordinary shortcut Collatz orbit are 0.
F = 0 at odd width k = 2r+1: the entrance is not forced and P_1, P_3, ..., P_{2r-1} are 0.
From an F = 0 state exactly one control keeps F = 0: a = P_k(x), the parity k ticks ahead.  This script lists the
cycles of that rule.  Every F = 0 state runs into one of them without leaving F = 0.

  python3 -B census.py KMIN KMAX        cycles of the rule (length, least element, size of basin) at each width
"""
import sys, numpy as np

def states(k):
    """All F = 0 residues, built from their free parities by inverting the shortcut steps."""
    r, p = k // 2, k % 2
    free = [j for j in range(k) if j % 2 != p] if p == 0 else [0] + [j for j in range(2, k, 2)]
    n = len(free); Q = 1 << k; inv3 = pow(3, -1, Q)
    ids = np.arange(1 << n, dtype=np.uint64)
    x = np.zeros(1 << n, dtype=np.uint64); scale = np.ones(1 << n, dtype=np.uint64); mask = np.uint64(Q - 1)
    for i, j in enumerate(free):          # increasing positions: the m-th odd tick has weight 3^-(m+1)
        bit = ((ids >> np.uint64(i)) & np.uint64(1)).astype(bool)
        scale = np.where(bit, (scale * np.uint64(inv3)) & mask, scale)
        x = np.where(bit, (x - (scale << np.uint64(j))) & mask, x)
    if p:                                 # drop forced entrances
        odd = (x & np.uint64(1)).astype(bool)
        forced = odd & (np.uint64(3) * x + np.uint64(1) >= np.uint64(2 * Q))
        x = x[~forced]
    return np.sort(x)

def T(x): return np.where(x & np.uint64(1), (np.uint64(3) * x + np.uint64(1)) >> np.uint64(1), x >> np.uint64(1))

def rule(k, X):
    """Successor of each F = 0 state under the control that keeps F = 0, and that control."""
    Q = np.uint64(1 << k); h = X.copy()
    for _ in range(k): h = T(h)
    a = h & np.uint64(1)
    N = T((T(X) + a * (Q >> np.uint64(1))) & (Q - np.uint64(1))) & (Q - np.uint64(1))
    return N, a

def cycles(k):
    X = states(k); N, a = rule(k, X)
    idx = np.searchsorted(X, N); assert np.array_equal(X[idx], N), "rule left F = 0"
    g = idx.copy(); steps = 1
    while steps < len(X): g = g[g]; steps *= 2
    on = np.unique(g)                      # indices on cycles
    out = []; seen = set()
    root = {}
    for i in on:
        if int(i) in seen: continue
        c = [int(i)]; j = int(idx[i])
        while j != int(i): c.append(j); j = int(idx[j])
        seen.update(c); m = min(c)
        for j in c: root[j] = m
        out.append(c)
    basin = {}
    lab = np.array([root[int(j)] for j in on]); 
    which = lab[np.searchsorted(on, g)]
    for m, cnt in zip(*np.unique(which, return_counts=True)): basin[int(m)] = int(cnt)
    return X, idx, [(len(c), int(X[min(c)]), basin[min(c)], [int(X[j]) for j in c]) for c in out]

if __name__ == "__main__":
    for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        X, idx, cs = cycles(k)
        print("k=%d  F=0 states %d  cycles (length, least element, basin):" % (k, len(X)), [c[:3] for c in sorted(cs, key=lambda c: c[1])], flush=True)
