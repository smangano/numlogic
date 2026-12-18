"""Twisted pile-up counts.
Surv_n = residues mod 8^n of seeds that survive n pairs (2^n points).
W_u(t, n) = largest number of points of u*Surv_n (mod 8^n) in a cyclic window of length 8^t.
Fibre bound (board entry of 2026-12-13, 'rarity attempt'): any window of length 8^m holds at most
2^(m-t) * W_u(t, t+k) seeds surviving m+k pairs, where u = 9^-(m-t) mod 8^(t+k).
Run: python3 twist.py     (numpy; about two minutes)."""
import sys, numpy as np

def surv(n):
    M = 8**n
    pts = np.zeros(1, dtype=np.int64)
    for j in range(n):
        a = (-(8**j) * pow(9, -(j + 1), M)) % M
        pts = np.concatenate([pts, (pts + a) % M])
    return pts

def brute(n, lim):
    out = []
    for s in range(lim):
        w, ok = s, True
        for _ in range(n):
            if w % 8 == 0: w = 9 * w // 8
            elif w % 8 == 7: w = (9 * w + 1) // 8
            else: ok = False; break
        if ok: out.append(s)
    return out

def wmax_rows(P, M, L):
    """P: rows of points mod M. Largest count in a cyclic window of length L, per row."""
    P = np.sort(P, axis=1)
    n = P.shape[1]
    best = np.ones(P.shape[0], dtype=np.int64)
    c = 1
    while c < n:
        # is there a run of c+1 consecutive sorted points (cyclically) spanning < L ?
        gap = (np.roll(P, -c, axis=1) - P) % M
        hit = (gap < L).any(axis=1)
        if not hit.any(): break
        best[hit] = c + 1
        c += 1
    return best

def table(t, k, chunk=1 << 14):
    n = t + k; M = 8**n; S = surv(n)
    U = np.arange(1, M, 8, dtype=np.int64)          # all units = 1 mod 8 = all powers of 9
    res = np.empty(len(U), dtype=np.int64)
    for i in range(0, len(U), chunk):
        u = U[i:i + chunk, None]
        res[i:i + chunk] = wmax_rows((u * S[None, :]) % M, M, 8**t)
    return U, res

if __name__ == "__main__":
    for n in (3, 4, 5):
        assert sorted(surv(n).tolist()) == brute(n, 8**n)
    print("survivor residues equal brute force for n = 3, 4, 5")
    # direct check of the fibre bound on real windows, small case
    for m, k, t in ((4, 1, 2), (5, 2, 2), (4, 2, 3)):
        n = m + k; M = 8**n; S = np.sort(surv(n))
        direct = int(wmax_rows(S[None, :], M, 8**m)[0])
        u = pow(9, -(m - t), 8**(t + k))
        T = surv(t + k)
        w = int(wmax_rows(((u * T) % 8**(t + k))[None, :], 8**(t + k), 8**t)[0])
        print("m=%d k=%d t=%d: true window max %d <= 2^(m-t)*W_u = %d" % (m, k, t, direct, 2**(m - t) * w))
        assert direct <= 2**(m - t) * w
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    print("t k | trivial 2^t | max over u | min over u | mean | share of u at max | average count 2^(t-2k)")
    for n in range(2, maxn + 1):
        for k in range(1, n):
            t = n - k
            U, r = table(t, k)
            print("%d %d | %3d | %3d | %3d | %.3f | %.4f | %.3f" % (t, k, 2**t, r.max(), r.min(), r.mean(), (r == r.max()).mean(), 2.0**(t - 2*k)))
