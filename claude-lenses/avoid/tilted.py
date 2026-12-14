"""Decay rates for avoiders of a residue class, with and without a size constraint.

Chain on residues mod 2^MB under C (odd: n -> 3n+1; even: two halves, weight 1/2
each), with the forbidden residues deleted.
  rho(0)  : decay per step of P(avoid for t steps)            (the plain law)
  drift   : mean log2 growth per step of an orbit conditioned to keep avoiding
  rho*    : min over s >= 0 of rho(s), where step weights are multiplied by
            2^(s * log2-growth).  This is the decay per step of
            P(avoid for t steps and not shrink), the law relevant for integers
            below a fixed bound once t is large.
usage: tilted.py MB FMASK
"""
import sys, math
import numpy as np

LOG3 = math.log2(3)


def matrix(mb, fmask, s):
    M = 1 << mb
    A = np.zeros((M, M))
    for r in range(M):
        if (fmask >> r) & 1:
            continue
        if r & 1:
            x = (3 * r + 1) % M
            if not (fmask >> x) & 1:
                A[r, x] += 2 ** (s * LOG3)
        else:
            for x in (r // 2, r // 2 + M // 2):
                if not (fmask >> x) & 1:
                    A[r, x] += 0.5 * 2 ** (-s)
    return A


def rho(mb, fmask, s):
    return max(abs(np.linalg.eigvals(matrix(mb, fmask, s))))


def main():
    mb, fmask = int(sys.argv[1]), int(sys.argv[2])
    r0 = rho(mb, fmask, 0.0)
    h = 1e-5
    drift = (math.log2(rho(mb, fmask, h)) - math.log2(rho(mb, fmask, -h))) / (2 * h)
    lo, hi = 0.0, 3.0
    for _ in range(200):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if rho(mb, fmask, a) < rho(mb, fmask, b):
            hi = b
        else:
            lo = a
    s = (lo + hi) / 2
    rs = rho(mb, fmask, s)
    print(f"MB={mb} FMASK={fmask}: rho(0)={r0:.6f}  conditioned drift={drift:+.4f} bits/step  "
          f"s*={s:.4f}  rho*={rs:.6f} (2^{math.log2(rs):.5f})")


if __name__ == "__main__":
    main()
