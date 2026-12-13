"""Physical-space form of the low-frequency bound.
sigma_n = P2 * P3 * (middle), so  N(window of length 8^m) <= 2^n * sup_x (P2*P3)(window).
P2: levels j >= n-k (atoms in (1/8^k)Z).  P3: levels j < J (atoms within 8^-(n-J) of (1/9^J)Z).
Prints the largest number of pairs (a,b) whose sum falls in one window of length 8^-k.
Run: python3 conv.py
"""
from fractions import Fraction as F
import math, bisect
from riesz import residues

def sums(n, k, J):
    a, _ = residues(n); M = 8**n
    lo = [0]
    for j in range(J): lo = lo + [(x + a[j]) % M for x in lo]
    hi = [0]
    for j in range(n-k, n): hi = hi + [(x + a[j]) % M for x in hi]
    pts = sorted((x + y) % M for x in lo for y in hi)
    return pts, M

for n, k in ((21, 4), (21, 5), (21, 6), (21, 7)):
    J = int(k*math.log(8)/math.log(9))
    pts, M = sums(n, k, J)
    W = M // 8**k                      # window length 8^m as an integer
    ext = pts + [p + M for p in pts[:2**(k+J)]]
    best = 0; j = 0
    for i in range(len(pts)):
        while ext[j] - ext[i] < W and j < len(ext)-1: j += 1
        best = max(best, j - i)
    print("n=%d k=%d J=%d: pairs=2^%d, largest window count=%d (trivial bound 2^J=%d, random-model mean %.3f)"
          % (n, k, J, k+J, best, 2**J, 2.0**(k+J)/8**k))
