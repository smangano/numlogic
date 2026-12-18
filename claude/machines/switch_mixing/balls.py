"""balls.py - forward and backward balls in the component of 0.
For each N: the smallest and median number of vertices reachable in exactly N pairs from a vertex (rows of A^N) and
the same for vertices that reach a given vertex (columns), as shares of the component; and the forward ball of 0.
If every forward ball and every backward ball exceeds one half at some N, any two vertices are joined in 2N pairs.
Run: python3 -B balls.py K"""
import sys, numpy as np
from gap import build
k = int(sys.argv[1]); A, w, g = build(k); n = A.shape[0]; M = A.copy()
for N in range(1, 4 * k):
    r = np.diff(M.tocsr().indptr) / n; c = np.diff(M.tocsc().indptr) / n
    print("k=%d N=%2d forward min %.3f median %.3f from 0 %.3f | backward min %.3f median %.3f into 0 %.3f" % (k, N, r.min(), np.median(r), r[0], c.min(), np.median(c), c[0]), flush=True)
    if r.min() > 0.5 and c.min() > 0.5: break
    M = M @ A; M.data[:] = 1
