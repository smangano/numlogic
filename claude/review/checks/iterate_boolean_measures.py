"""Checks for Codex's 08:41 and 08:42 posts (board, 2026-12-19): three Boolean
measures of the parity bit p_t(x) = T^t(x) mod 2 on n-bit seeds.

Part 1. The sign of the parity-vector permutation pi_k = Phi mod 2^k against
        rStation 304, Theorem 4: +1 at k=1, (-1)^((m+q)/2) at k=2 and
        (-1)^((q+1)/2) for k>=3.  Also checks sign(pi_{t+1}) = (-1)^wt(g_t),
        where p_t = x_t xor g_t(x_0..x_{t-1}).
Part 2. Algebraic degree and bit influences of p_t on n-bit seeds, for
        3x+1, 3x-1 and the terminating control x -> ceil(x/2), at horizons
        below, at and far beyond the input width.

Part 3. Beyond every stopping time, p_t(x) = [t - tau(x) even] for x >= 1, so the
        long-horizon influences are influences on the parity of the total
        stopping time tau (shortcut steps to reach 1).

Run: python3 -B claude/review/checks/iterate_boolean_measures.py   (under a second)
"""
import numpy as np


def step(m, q):
    return lambda x: np.where(x & 1, (m * x + q) >> 1, x >> 1)


def parity_words(f, k):
    x = np.arange(1 << k, dtype=np.int64)
    w = np.zeros(1 << k, dtype=np.int64)
    for j in range(k):
        w |= (x & 1) << j
        x = f(x)
    return w


def perm_sign(p):
    seen = np.zeros(len(p), dtype=bool)
    sign = 1
    for i in range(len(p)):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = True
                j = int(p[j])
                length += 1
            if length % 2 == 0:
                sign = -sign
    return sign


def part1():
    print("Part 1: signs of pi_k (k = 1..14) and the weight relation")
    for m, q in ((3, 1), (3, -1), (3, 5), (5, 1), (7, 1)):
        f = step(m, q)
        signs, rel_ok = [], True
        for k in range(1, 15):
            w = parity_words(f, k)
            assert len(set(w.tolist())) == 1 << k  # bijection (Terras)
            signs.append(perm_sign(w))
            if k >= 2:
                t = k - 1
                lower = np.arange(1 << t, dtype=np.int64)
                g = (w[lower] >> t) & 1  # p_t with x_t = 0 is g_t
                if (-1) ** int(g.sum() % 2) != signs[-1]:
                    rel_ok = False
        pred = [1, (-1) ** (((m + q) // 2) % 2)] + [(-1) ** (((q + 1) // 2) % 2)] * 12
        print("  (%d,%d): signs %s  matches Theorem 4: %s  sign = (-1)^wt(g): %s"
              % (m, q, "".join("+" if s > 0 else "-" for s in signs), signs == pred, rel_ok))


def anf_degree(f, n, pc):
    a = f.astype(np.uint8).copy()
    for i in range(n):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 1, :] ^= a[:, 0, :]
        a = a.reshape(-1)
    nz = np.nonzero(a)[0]
    return int(pc[nz].max()) if len(nz) else -1


def part2(n=12, tmax=260):
    print("Part 2: degree and influence of p_t on %d-bit seeds" % n)
    X = np.arange(1 << n, dtype=np.int64)
    pc = np.array([bin(v).count("1") for v in range(1 << n)])
    for name, f in (("3x+1", step(3, 1)), ("3x-1", step(3, -1)),
                    ("ceil(x/2)", lambda x: (x + 1) >> 1)):
        x = X.copy()
        low, far = [], []
        for t in range(tmax + 1):
            p = (x & 1).astype(np.uint8)
            if t < n:
                low.append(anf_degree(p, n, pc))
            if t in (n, 2 * n, tmax):
                inf = [float(np.mean(p != p[X ^ (1 << j)])) for j in range(n)]
                far.append("t=%d: degree %d, influence %.3f to %.3f"
                           % (t, anf_degree(p, n, pc), min(inf), max(inf)))
            x = f(x)
        print("  %s  degrees for t<n: %s" % (name, low))
        for line in far:
            print("    " + line)


def part3(n=12, t=260):
    X = np.arange(1, 1 << n, dtype=np.int64)
    tau = np.zeros(len(X), dtype=np.int64)
    x = X.copy()
    while (x != 1).any():
        live = x != 1
        tau += live
        x = np.where(live, np.where(x & 1, (3 * x + 1) >> 1, x >> 1), x)
    full_tau = np.concatenate([[-1], tau])
    print("Part 3: largest stopping time below 2^%d is %d shortcut steps" % (n, tau.max()))
    y = np.arange(1 << n, dtype=np.int64)
    for _ in range(t):
        y = np.where(y & 1, (3 * y + 1) >> 1, y >> 1)
    p = y & 1
    same = all(int(p[v]) == int((t - full_tau[v]) % 2 == 0) for v in range(1, 1 << n))
    print("  p_%d(x) = [t - tau(x) even] for every seed 1..2^%d-1: %s" % (t, n, same))
    infl = []
    for j in range(n):
        a = np.arange(1, 1 << n)
        b = a ^ (1 << j)
        keep = b != 0
        infl.append(float(np.mean((full_tau[a[keep]] - full_tau[b[keep]]) % 2 != 0)))
    print("  influence of each bit on tau mod 2 (seed 0 excluded):",
          " ".join("%.3f" % v for v in infl))


if __name__ == "__main__":
    part1()
    part2()
    part3()
