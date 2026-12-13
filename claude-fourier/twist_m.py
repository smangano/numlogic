"""Which pair counts m get a rigorous gain from the fibre bound, and how much.
g_k(m) = min over 1 <= t <= T of W_u(t,t+k)/2^t with u = 9^-(m-t) mod 8^(t+k).
Then every window of length 8^m (m >= T) holds at most g_k(m)*2^m seeds surviving m+k pairs.
g_k depends on m mod 8^(T+k-1).  Run: python3 twist_m.py   (about two minutes)."""
import numpy as np
from twist import table, surv, wmax_rows

def g(k, T):
    period = 8**(T + k - 1)
    m = np.arange(period, dtype=np.int64)
    best = np.ones(period)
    for t in range(1, T + 1):
        n = t + k; M = 8**n
        U, r = table(t, k)
        # powers of 9^-1 mod M, indexed by exponent mod 8^(n-1)
        per = 8**(n - 1)
        pw = np.empty(per, dtype=np.int64); x = 1; inv = pow(9, -1, M)
        for c in range(per):
            pw[c] = x; x = x * inv % M
        u = pw[(m - t) % per]
        best = np.minimum(best, r[(u - 1) // 8] / 2.0**t)
    return best

if __name__ == "__main__":
    # one extra pair, t = 1: the classes m mod 8 with a factor-2 gain
    U, r = table(1, 1)
    good = [mm for mm in range(8) if r[(pow(9, -(mm - 1), 64) - 1) // 8] == 1]
    print("t=1, k=1: gain for m mod 8 in", good)
    for k, T in ((1, 6), (2, 5), (3, 4)):
        b = g(k, T)
        vals, cnt = np.unique(b, return_counts=True)
        print("k=%d, t<=%d, m mod 8^%d: worst factor %.4f, mean %.4f, share of m with no gain %.5f"
              % (k, T, T + k - 1, b.max(), b.mean(), (b == 1).mean()))
        worst = np.nonzero(b == b.max())[0]
        print("   worst classes m =", worst[:12].tolist(), "(as signed:", [int(w) if w < 8**(T+k-1)//2 else int(w) - 8**(T+k-1) for w in worst[:12]], ")")
    # direct check on true windows for small m
    for mm in range(2, 7):
        S = surv(mm + 1)
        print("m=%d: true largest window count for m+1 pairs = %d, trivial 2^m = %d"
              % (mm, int(wmax_rows(S[None, :], 8**(mm + 1), 8**mm)[0]), 2**mm))
