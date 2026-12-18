"""The difference/sum ladder above the aligned-pair map.     Run: python3 ladder.py [m]

System with digit set Dset:  8 D' = 9 D + d,  d in Dset  (d is forced by D mod 8).
  aligned pairs      : Dset = {0,1}
  differences w - w' : Dset = {-1,0,1}        ("S3";  fixed points 0, 1, -1)
  k-fold sums        : Dset = {0..k}          ("H_k"; H_1 = aligned pairs, H_6 = ceiling map
                                               D -> ceil(9D/8) never hitting 1 mod 8)
Part A (exact, small n): the survivor set S_n mod 8^n satisfies S_n - S_n = S3_n, so the least cyclic
  gap between survivors is the least nonzero element of S3_n, and a window of length W holds at most
  1 + #{D in S3_n : 0 < D < W} survivors.
Part B: lifetimes of all seeds below 8^m in each system against the random model X (s/8)^n, and
  against the number of survivors an infinite aligned path from a seed w0 would force.
"""
import sys, math
import numpy as np

def residues(n, digits):
    M = 8**n
    pts = np.zeros(1, dtype=np.int64)
    for j in range(n):
        a = (-pow(8, j)*pow(9, -(j+1), M)) % M
        pts = np.concatenate([(pts + d*a) % M for d in digits])
    return pts, M

print("Part A")
for n in range(2, 14):
    S, M = residues(n, (0, 1)); S3, _ = residues(n, (-1, 0, 1))
    S = np.sort(S); S3s = np.unique(S3)
    if n <= 9:
        diff = np.unique((S[:, None] - S[None, :]) % M)
        assert np.array_equal(diff, S3s), n
    gaps = np.diff(np.concatenate([S, S[:1] + M]))
    pos = S3s[S3s > 0]; sym = np.minimum(pos, M - pos)
    assert gaps.min() == sym.min()
    nontriv = np.sort(sym[sym > 1])
    J = int((n/(1+math.log(8)/math.log(9)))*math.log(8)/math.log(9)); W = 8**J
    print("n=%2d  least gap %d (the pair -1,0); least nontrivial gap %d = (8/3)^n x %.2f;"
          " nontrivial S3 elements below 8^%d: %d"
          % (n, gaps.min(), nontriv[0], nontriv[0]/(8/3)**n, J, int((nontriv < W).sum()//1)))

def lifetimes(X, allowed, nmax, chunk=1 << 22):
    """counts[n] = number of D in [2, X) surviving at least n steps."""
    counts = np.zeros(nmax+1, dtype=np.int64); best = (0, 0)
    ok = np.zeros(8, dtype=bool); dig = np.zeros(8, dtype=np.int64)
    for r in range(8):
        for d in allowed:
            if (9*r + d) % 8 == 0: ok[r] = True; dig[r] = d
    for lo in range(2, X, chunk):
        D = np.arange(lo, min(X, lo+chunk), dtype=np.int64); seed = D.copy()
        n = 0
        while D.size and n < nmax:
            counts[n] += D.size
            r = D & 7; keep = ok[r]
            D = D[keep]; seed = seed[keep]; r = r[keep]
            D = (9*D + dig[r]) >> 3
            n += 1
            if D.size and n > best[0]: best = (n, int(seed[0]))
        if D.size: counts[nmax] += D.size
    return counts, best

m = int(sys.argv[1]) if len(sys.argv) > 1 else 8
X = 8**m
print("\nPart B: seeds 2 <= D < 8^%d" % m)
systems = [("aligned pairs {0,1}", (0, 1)), ("S3 {-1,0,1}", (-1, 0, 1)), ("H_2 {0..2}", (0, 1, 2)),
           ("H_3 {0..3}", range(4)), ("H_4 {0..4}", range(5)), ("H_5 {0..5}", range(6)),
           ("H_6 {0..6}", range(7))]
for name, ds in systems:
    s = len(list(ds)); nmax = 400
    c, best = lifetimes(X, list(ds), nmax)
    last = int(np.nonzero(c)[0].max())
    model_last = math.log(X)/math.log(8/s)
    # goodness of the random model while counts are large
    rows = [n for n in range(1, last+1) if c[n] >= 1000]
    dev = max(abs(c[n]/(X*(s/8)**n) - 1) for n in rows) if rows else float('nan')
    print("%-20s s=%d: longest life %3d pairs (seed %d); model log X/log(8/s) = %.1f;"
          " largest relative deviation from X(s/8)^n while count >= 1000: %.3f"
          % (name, s, last, best[1], model_last, dev))
    print("      counts at n = last-6..last:", [int(v) for v in c[max(0, last-6):last+1]])
