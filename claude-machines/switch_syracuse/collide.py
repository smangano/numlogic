"""collide.py - collision counts in the low pair graph.

W_N(x, y) = number of legal control words of N pairs from x to y.  A collision is a pair of control words from the
same start with the same end, so the number of collisions is sum_y W_N(x, y)^2.  By Cauchy-Schwarz the ball of
radius N around x has at least (sum_y W)^2 / sum_y W^2 points.  This prints, for start 0 and for the worst of a
sample of starts in the component of 0,

    ratio_N(x) = n * sum_y W_N(x,y)^2 / (sum_y W_N(x,y))^2,       n = size of the component of 0,

which is 1 for a perfectly even spread and n / ratio is the guaranteed ball size.

With "back" as a fourth argument the walks run backward inside the component: W_N(x, y) summed over starts x.

  python3 -B collide.py KMIN KMAX [SAMPLES] [back]
"""
import sys
import numpy as np

def succ(k):
    Q = 1 << k; L = np.arange(Q, dtype=np.int64)
    T = np.where(L % 2 == 0, L // 2, (3 * L + 1) // 2)
    out = []
    for a in (0, 1):
        M = (T + a * (Q // 2)) % Q
        N = np.where(M % 2 == 0, M // 2, (3 * M + 1) // 2) % Q
        ok = np.ones(Q, bool) if a else ~((L % 2 == 1) & (3 * L + 1 >= 2 * Q))
        out.append((N, ok))
    return Q, out

def component(Q, out):
    seen = np.zeros(Q, bool); seen[0] = True; front = np.array([0])
    while len(front):
        nxt = np.concatenate([N[front][ok[front]] for N, ok in out]); nxt = np.unique(nxt)
        front = nxt[~seen[nxt]]; seen[front] = True
    return seen

def ratios(k, Q, out, n, x, nmax, comp=None):
    w = np.zeros(Q); w[x] = 1.0; res = []
    for _ in range(nmax):
        v = np.zeros(Q)
        if comp is None:
            for N, ok in out: v += np.bincount(N[ok], weights=w[ok], minlength=Q)
        else:
            for N, ok in out: v += np.where(ok, w[N], 0.0)
            v[~comp] = 0.0
        w = v / v.sum(); res.append(n * float((w * w).sum()))
    return res

if __name__ == "__main__":
    samples = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    back = len(sys.argv) > 4 and sys.argv[4] == "back"
    rng = np.random.default_rng(1)
    for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        Q, out = succ(k); comp = component(Q, out); n = int(comp.sum()); nmax = 3 * k
        c = comp if back else None
        r0 = ratios(k, Q, out, n, 0, nmax, c)
        starts = rng.choice(np.flatnonzero(comp), samples, replace=False)
        rs = np.array([ratios(k, Q, out, n, int(x), nmax, c) for x in starts]).max(axis=0)
        pick = [k // 2, (3 * k) // 4, k, (3 * k) // 2, 2 * k, 3 * k]
        print("k=%d n=%d  start 0: %s | worst of %d starts: %s" % (k, n,
              " ".join("N=%d:%.3g" % (N, r0[N - 1]) for N in pick), samples,
              " ".join("N=%d:%.3g" % (N, rs[N - 1]) for N in pick)), flush=True)
