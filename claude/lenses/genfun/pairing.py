#!/usr/bin/env python3
"""Finite-size test of the pairing bound (fourier_wren, rStation 40, Theorem 1)
adapted to gaps 1 and 2 with P(1) = 1/phi, as proposed by Codex on 2026-12-14.

mu is the law of the infinite composition of g_a(z) = (2^a z - 1)/3.  The proof
bounds |mu^(b/2^m)| by the expectation of a product of |cos| factors over the
mixed pairs in a window of K pairs that starts when the total duration first
reaches T = m - 1 - R.  That expectation depends on b only through b mod 2^R.

  pairing.py exact MMAX        sup over odd b of |mu^(b/2^m)|, m <= MMAX, exact recursion
  pairing.py window m R        the window expectation for the true law, for every odd
                               b mod 2^R, against the value in the uniform model
"""
import sys
import numpy as np

PHI = (1 + 5 ** 0.5) / 2
P1 = 1 / PHI                    # P(gap 1); P(gap 2) = 1 - P1 = 1/phi^2


def exact(mmax):
    prev2 = np.ones(1, dtype=np.complex128)     # level -1: frequency is an integer
    prev1 = np.ones(1, dtype=np.complex128)     # level 0
    print("m  sup_odd|mu^(b/2^m)|  argmax")
    for m in range(1, mmax + 1):
        n = 1 << m
        b = np.arange(n, dtype=np.int64)
        c = (b * pow(3, -1, n)) & (n - 1)
        w = P1 * prev1[c & (len(prev1) - 1)] + (1 - P1) * prev2[c & (len(prev2) - 1)]
        w = w * np.exp(-2j * np.pi * (c / n))
        if m >= 4:
            a = np.abs(w[1::2])
            print(m, f"{a.max():.5f}", 2 * int(a.argmax()) + 1, flush=True)
        prev2, prev1 = prev1, w


def window(m, R):
    K = (R - 3) // 4                 # pair durations are 2, 3, 4, so 4K <= R - 3 suffices
    M = 1 << (R - 3)
    T = m - 1 - R
    pr = {2: P1 * P1, 3: 2 * P1 * (1 - P1), 4: (1 - P1) ** 2}
    # A[S] = vector over (number of pairs mod M) of P(walk visits S with that count)
    A = [np.zeros(M) for _ in range(T + 4)]
    A[0][0] = 1.0
    hit = {h: np.zeros(M) for h in range(T, T + 4)}
    for S in range(T):
        v = np.roll(A[S], 1)         # one more pair
        for d, q in pr.items():
            if S + d >= T:
                hit[S + d] += q * v
            else:
                A[S + d] += q * v
        A[S] = None
    total = sum(h.sum() for h in hit.values())
    tv = sum(np.abs(h - h.sum() / M).sum() for h in hit.values())
    print(f"m={m} R={R} K={K} M={M}: total mass {total:.12f}; "
          f"distance of (N_T mod M, overshoot) from the uniform model: {tv:.4f}")
    # G[h][Z] = E over window classes of prod_{mixed} |cos(pi Z 9^-(i-i*) / 2^r_i)|
    mod = 1 << R
    Zs = np.arange(1, mod, 2, dtype=np.int64)
    inv9 = pow(9, -1, mod)

    def G(H, Z, k):
        if k == 0:
            return np.ones(len(Z))
        r = m - 1 - H
        nxt = (Z * inv9) % mod
        cosf = np.abs(np.cos(np.pi * ((Z % (1 << r)) / (1 << r))))
        return (pr[2] * G(H + 2, nxt, k - 1) + pr[3] * cosf * G(H + 3, nxt, k - 1)
                + pr[4] * G(H + 4, nxt, k - 1))

    Gh = {h: G(h, Zs, K) for h in hit}
    # entry unit for frequency b: Z = b * (1/9) * 9^-N  (the sign of c' does not change |cos|)
    pw = np.array([pow(inv9, a + 1, mod) for a in range(M)], dtype=np.int64)
    worst, mean, worst_b = 0.0, 0.0, 0
    for b in range(1, mod, 2):
        Z = (b * pw) % mod
        val = sum((hit[h] * Gh[h][(Z - 1) // 2]).sum() for h in hit)
        mean += val
        if val > worst:
            worst, worst_b = val, b
    mean /= mod // 2
    kappa = (1 + 2 ** -0.5) / 2
    model_bound = (1 - pr[3] * (1 - kappa)) ** K
    print(f"  window expectation, true law: max over odd b = {worst:.5f} (b = {worst_b}), mean = {mean:.5f}")
    print(f"  bound proved in the uniform model: {model_bound:.5f}")


if __name__ == "__main__":
    if sys.argv[1] == "exact":
        exact(int(sys.argv[2]))
    else:
        window(int(sys.argv[2]), int(sys.argv[3]))
