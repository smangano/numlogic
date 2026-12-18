"""tree.py - how long walks from one vertex stay distinct.
For each N prints the largest number of N-pair walks between any two vertices of the component of 0 (largest entry
of A^N) and the share of vertex pairs joined by at least one walk.  Run: python3 -B tree.py K"""
import sys, numpy as np
from gap import build
k = int(sys.argv[1]); A, w, g = build(k); n = A.shape[0]; M = A.copy()
for N in range(1, k + 3):
    print("k=%d N=%2d  most walks between two vertices: %d   pairs joined: %.4f" % (k, N, int(M.max()), M.nnz / n / n), flush=True)
    if M.nnz > 0.6 * n * n: break
    M = M @ A
