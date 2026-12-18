"""Count closed walks 0 -> 0 of exactly N pairs in the guarded low graph, by number of odd inputs s,
and compare with the random model: about 2^(N-k) closed walks, s distributed like Binomial(2N-k, 1/2).
Positive weight means s > N.
Run: python3 count.py 12 44"""
import sys, numpy as np
from math import comb
def run(k, Nmax):
    Q = 1 << k; L = np.arange(Q, dtype=np.int64)
    Tv = lambda x: np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)
    x = Tv(L); legal0 = ~((L % 2 == 1) & (3 * L + 1 >= 2 * Q))
    M0 = x % Q; M1 = (x + Q // 2) % Q
    s = [Tv(M0) % Q, Tv(M1) % Q]; o = [(L % 2) + (M0 % 2), (L % 2) + (M1 % 2)]
    S = 2 * Nmax + 1
    cnt = np.zeros((Q, S)); cnt[0, 0] = 1
    print(" N | closed walks | model 2^(N-k) | ratio | mean s (model (2N-k)/2) | positive walks | model")
    for N in range(1, Nmax + 1):
        new = np.zeros((Q, S))
        for a in (0, 1):
            src = cnt if a else cnt * legal0[:, None]
            for d in (0, 1, 2):
                rows = np.nonzero(o[a] == d)[0]
                if len(rows) == 0: continue
                sh = np.zeros((len(rows), S)); sh[:, d:] = src[rows, :S - d]
                np.add.at(new, s[a][rows], sh)
        cnt = new
        row = cnt[0]; tot = row.sum()
        if tot == 0 or N < k // 2 + 1: continue
        m = 2 * N - k
        pos = row[N + 1:].sum(); mod = sum(comb(m, j) for j in range(N + 1, m + 1)) / 2.0**N if m > N else 0.0
        mean = (row * np.arange(S)).sum() / tot
        if N % 2 == 0 or pos > 0 and N < 2.2 * k:
            print("%2d | %.4g | %.4g | %.3f | %.2f (%.1f) | %.4g | %.4g" % (N, tot, 2.0**(N - k), tot / 2.0**(N - k), mean, m / 2, pos, mod))
k = int(sys.argv[1]); run(k, int(sys.argv[2]))
