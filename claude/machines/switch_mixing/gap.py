"""gap.py - spectral data of the low pair graph on the component of 0.

A = adjacency matrix of the pair graph restricted to the vertices 0 can reach (for k <= 26 that is the strongly
connected component of 0, see paper/switch-loops.md).  The number of closed walks at 0 with N pairs is (A^N)_{00}.
Prints the two largest eigenvalue moduli of A and their ratio, the same for the walk that picks a legal control
uniformly at random, and the tilted top eigenvalue at slopes +-1 (weight w counted as exp(theta*w)).

  python3 -B gap.py KMIN KMAX
"""
import sys, numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigs
from scipy.sparse.csgraph import breadth_first_order

def build(k):
    Q = 1 << k; L = np.arange(Q, dtype=np.int64)
    Tv = lambda x: np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)
    guard = (L % 2 == 1) & (3 * L + 1 >= 2 * Q); x1 = Tv(L)
    s0 = Tv(x1 % Q) % Q; s1 = Tv((x1 + Q // 2) % Q) % Q
    w = np.array([-1, 0, 0, 1])[L % 4]
    src = np.concatenate([L[~guard], L]); dst = np.concatenate([s0[~guard], s1])
    A = csr_matrix((np.ones(len(src)), (src, dst)), shape=(Q, Q))
    comp = np.sort(breadth_first_order(A, 0, directed=True, return_predecessors=False))
    A = A[comp][:, comp]
    return A, w[comp], guard[comp]

def top(M, n=3):
    v = eigs(M, k=n, which="LM", return_eigenvectors=False, maxiter=20000, tol=1e-9)
    return sorted(np.abs(v), reverse=True)

if __name__ == "__main__":
    for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        A, w, guard = build(k); n = A.shape[0]
        a = top(A)
        deg = np.asarray(A.sum(axis=1)).ravel(); P = csr_matrix(A.multiply(1 / deg[:, None]))
        p = top(P)
        tilt = [top(csr_matrix(A.multiply(np.exp(th * w)[:, None])), 1)[0] for th in (-1.0, 1.0)]
        print("k=%2d n=%7d  A: %.4f %.4f ratio %.4f | random walk: %.4f %.4f | tilted top at -1, +1: %.4f %.4f" % (k, n, a[0], a[1], a[1] / a[0], p[0], p[1], tilt[0], tilt[1]), flush=True)
