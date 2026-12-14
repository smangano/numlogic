"""Expected number of seeds below 2^L that first meet F at a step >= t, when
the bits are independent AND an orbit that falls to 1 has converged.

The plain law ignores that an integer orbit which shrinks by the size of its
seed has converged.  Here a path with a odd steps and b halvings is killed when
seed * 3^a / 2^b <= 4.  Seeds of size 2^k have weight 2^(k-L).
usage: barrier.py MB FMASK L t1 t2 ...
"""
import sys, math
import numpy as np

LOG3 = math.log2(3)


def tails(mb, fmask, L, tmax):
    M = 1 << mb
    ok = [not (fmask >> r) & 1 for r in range(M)]
    out = np.zeros(tmax + 1)
    A = tmax + 2
    val = np.add.outer(np.arange(A) * LOG3, -np.arange(A))      # value[a, b]
    for k in range(1, L + 1):
        alive_region = val > -(k - 2)                           # seed 2^k, iterate > 4
        p = np.zeros((M, A, A))
        for r in range(M):
            if ok[r]:
                p[r, 0, 0] = 1.0 / M
        w = 2.0 ** (k - L - 1)                                  # seeds in [2^(k-1), 2^k)
        dead0 = sum(1.0 / M for r in range(M) if not ok[r])
        out[0] += w * dead0
        for t in range(1, tmax + 1):
            q = np.zeros_like(p)
            dead = 0.0
            for r in range(M):
                if not ok[r]:
                    continue
                if r & 1:
                    x = (3 * r + 1) % M
                    if ok[x]:
                        q[x, 1:, :] += p[r, :-1, :]
                    else:
                        dead += p[r].sum()
                else:
                    for x in (r // 2, r // 2 + M // 2):
                        if ok[x]:
                            q[x, :, 1:] += 0.5 * p[r, :, :-1]
                        else:
                            dead += 0.5 * p[r].sum()
            q *= alive_region
            p = q
            out[t] += w * dead                                  # deaths exactly at step t
    out = out[::-1].cumsum()[::-1]                              # deaths at step >= t (up to tmax)
    return out * 2.0 ** L


if __name__ == "__main__":
    mb, fmask, L = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    ts = [int(x) for x in sys.argv[4:]]
    res = tails(mb, fmask, L, max(ts) + 150)
    for t in ts:
        print(t, f"{res[t]:.4g}")
