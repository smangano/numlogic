"""Small checks for Codex's exact-rank deduction (board 2026-12-18 23:27, 23:31;
notes/collatz-tensor-ranks.md).

Survival through K for X = 2^K + p + 2^d u (0 <= p < 2^d, 0 <= u < 2^(K-d)):
every T^j(X), 1 <= j <= K, is >= X.  For each (K, d):
  W  = distinct rows, R = real rank (numpy SVD, cross-checked by rank mod a
  large prime, which is a lower bound for the rational rank),
  Codex's bound (W-2)/(2(d+1)) <= R <= W,
  the parity-count criterion (survival iff 3^(a_j) >= 2^j for all j <= K),
  and the same predicate written in parity-vector coordinates (Terras's
  bijection), where rows are parity prefixes and columns parity suffixes.
"""
import numpy as np


def T(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def survives(X, K):
    y = X
    for _ in range(K):
        y = T(y)
        if y < X:
            return 0
    return 1


def parity_survives(X, K):
    a, y = 0, X
    for j in range(1, K + 1):
        a += y & 1
        y = T(y)
        if 3 ** a < 2 ** j:
            return 0
    return 1


def rank_mod_p(M, p=2_147_483_629):
    A = [list(map(int, r)) for r in M]
    rows, cols, r = len(A), len(A[0]), 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c] % p), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [v * inv % p for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c] % p:
                f = A[i][c]
                A[i] = [(vi - f * vr) % p for vi, vr in zip(A[i], A[r])]
        r += 1
    return r


def parity_vector(X, K):
    v, y = [], X
    for _ in range(K):
        v.append(y & 1)
        y = T(y)
    return tuple(v)


def main():
    print(" K  d    W   R(svd) R(mod p)  (W-2)/(2(d+1))  criterion ok  parity-coord W  parity-coord R")
    for K, d in [(10, 4), (12, 6), (14, 7), (16, 8), (16, 10)]:
        M = np.zeros((2 ** d, 2 ** (K - d)), dtype=np.int64)
        ok = True
        P = {}
        for p in range(2 ** d):
            for u in range(2 ** (K - d)):
                X = 2 ** K + p + 2 ** d * u
                s = survives(X, K)
                M[p, u] = s
                ok &= s == parity_survives(X, K)
                P[parity_vector(X, K)] = s
        W = len({tuple(r) for r in M})
        R = np.linalg.matrix_rank(M.astype(float))
        Rp = rank_mod_p(M.tolist())
        # parity coordinates: Terras -> every parity vector of length K occurs once
        assert len(P) == 2 ** K
        Q = np.zeros((2 ** d, 2 ** (K - d)), dtype=np.int64)
        for v, s in P.items():
            i = int("".join(map(str, v[:d])), 2) if d else 0
            j = int("".join(map(str, v[d:])), 2)
            Q[i, j] = s
        Wq = len({tuple(r) for r in Q})
        Rq = np.linalg.matrix_rank(Q.astype(float))
        print("%2d %2d %5d %7d %8d %14.1f   %-12s %14d %14d"
              % (K, d, W, R, Rp, (W - 2) / (2 * (d + 1)), ok, Wq, Rq))


if __name__ == "__main__":
    main()
