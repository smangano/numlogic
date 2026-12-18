"""Largest number of survivors of n = k+J pairs in any window of length 8^J (J = floor(k log_9 8)),
over all window positions modulo 8^n.  An infinite aligned path would force at least about
17.65*J - const survivors in the window [0, 8^J).   Run: python3 pileup.py [kmax]
"""
import sys, math
def survivors(n):
    M = 8**n
    pts = [0]
    for j in range(n):
        a = (-pow(8, j) * pow(9, -(j+1), M)) % M
        pts = pts + [(x + a) % M for x in pts]
    return sorted(pts), M
kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 11
for k in range(3, kmax+1):
    J = int(k*math.log(8)/math.log(9)); n = k + J
    pts, M = survivors(n); W = 8**J
    ext = pts + [p + M for p in pts[:4096]]
    best = 0; j = 0
    for i in range(len(pts)):
        if j < i: j = i
        while j+1 < len(ext) and ext[j+1] - ext[i] < W: j += 1
        best = max(best, j - i + 1)
    low = sum(1 for p in pts if p < W)
    print("k=%2d J=%2d n=%2d: max over all windows = %d; in [0,8^J): %d (incl. w=0); mean %.2e; an infinite path needs about %.0f"
          % (k, J, n, best, low, 2.0**n*W/M, 17.65*J))
