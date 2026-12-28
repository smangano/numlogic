"""1494: the least possible price and its Hankel rank.
Any price V on tops with  W(y) V(P y) <= rho V(y)  (P = parent map, W = 4*2^th on G-type tops, 2^(-1-2th) otherwise) and V >= 1 satisfies
    V(y) >= 2^F(y),   F(y) = max over T >= 0 of  sum_{i<T} [ log2 W(P^i y) + lam ],   lam = -log2 rho.
Here F is computed from the first K bits under the top bit, for as many back-steps as those bits decide (F_K <= F).
A price read by a weighted automaton with D states gives a Hankel matrix (rows: first half of the word, columns: second half) of rank <= D.
Output: singular values of the matrix 2^F_K, and of F_K itself, K = 2*h."""
import sys, numpy as np
th, lam = 0.25, 0.04
def parent(y):
    """y: list of bits from the top (y[0] = 1). Returns (type, parent prefix) or None if the top run is not closed inside y."""
    n = len(y); i = 0
    while i < n and y[i] == 1: i += 1
    if i == n: return None
    r = i; q, m = divmod(r, 3)
    out = ([1] + [0,0,1]*(q-1)) if m == 0 else ([1,1] + [0,0,1]*q if m == 1 else [1,0,1] + [0,0,1]*q)
    typ = 'G' if m == 0 else 'S'
    while True:                      # tokens [0 1^r] that are closed by a following 0 inside y
        j = i + 1
        while j < n and y[j] == 1: j += 1
        if j >= n: break
        r = j - i - 1; q, m = divmod(r, 3)
        out += ([0], [1,1], [1,0,1])[m] + [0,0,1]*q; i = j
    return typ, out
def F(y):
    best = s = 0.0
    while True:
        p = parent(y)
        if p is None: return best
        s += (2 + th if p[0] == 'G' else -1 - 2*th) + lam; best = max(best, s); y = p[1]
h = int(sys.argv[1]); N = 1 << h; A = np.zeros((N, N))
for u in range(N):
    ub = [1] + [(u >> (h-1-k)) & 1 for k in range(h)]
    for v in range(N):
        A[u, v] = F(ub + [(v >> (h-1-k)) & 1 for k in range(h)])
print(f"K = {2*h} bits under the top; F: max {A.max():.2f}, mean {A.mean():.3f}, share with F > 0: {(A>0).mean():.3f}, mean of 2^F {np.mean(2**A):.3f}")
for name, M in (("2^F", 2.0**A), ("F", A)):
    s = np.linalg.svd(M, compute_uv=False); e = np.cumsum(s**2)/np.sum(s**2)
    print(name, "rank(1e-9):", int((s > 1e-9*s[0]).sum()), "of", N, "| values needed for 99%, 99.9%, 99.99% of the energy:", [int(np.searchsorted(e, x)+1) for x in (.99,.999,.9999)],
          "| first 12 singular values relative to the largest:", np.round(s[:12]/s[0], 4).tolist())
