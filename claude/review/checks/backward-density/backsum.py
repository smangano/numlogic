"""Smallest test of Codex's backward block-substitution proposal (board 21:22 UTC, 27 Dec).
Uniform random tops (top bit 1, K random bits below); the backward map of notes/1494-structure.md 7.1 runs on the top alone.
Summary s = leading run of ones L (kept exactly up to M, above that only L mod 3). The move is G iff L % 3 == 0, so the weight
2^(1 + (1+theta) dh), dh = +1 for G and -2 for S, is a function of s. Reports
 (a) exact-in-the-sample moment E_b[2^(T+(1+theta)h_T)] and its T-th root,
 (b) spectral radius of w(s) P(s'|s) (what a first-order chain on the summary would give),
 (c) spectral radius of w(s) max_c P(s'|s,c), c = previous summary (and previous two): what a rigorous bound that forgets everything
     except the summary must use, on this evidence.
python3 backsum.py M T samples K"""
import sys, random, collections, math
from multiprocessing import Pool
M, T, N, K = map(int, sys.argv[1:5])
def summ(cur):
    L = 0
    while L < len(cur) and cur[L] == 1: L += 1
    return L if L <= M else M + 1 + L % 3, L
def step(cur):
    z = len(cur) - 1
    while cur[z] == 1: z -= 1
    img = []; r = 0
    for d in range(z - 1, -1, -1):          # run of ones directly below d
        r = r + 1 if cur[d + 1] == 1 else 0
        img.append(cur[d] ^ (1 if r % 3 else 0))
    img.reverse(); L = 0
    while cur[L] == 1: L += 1
    return ([1] + img, -2) if L % 3 else (img[2:], 1)
def work(seed):
    rng = random.Random(seed); out = []
    for _ in range(N // 4):
        cur = [1] + [rng.getrandbits(1) for _ in range(K)]; path = []; h = []
        for t in range(T):
            s, L = summ(cur)
            if L >= len(cur) - 1 or len(cur) < 30: path = None; break
            cur, dh = step(cur); path.append(s); h.append(dh)
        if path: out.append((tuple(path), tuple(h)))
    return out
if __name__ == "__main__":
    with Pool(4) as p: R = [x for part in p.map(work, range(4)) for x in part]
    print("samples kept", len(R), "of", N, "| share first move G:", sum(h[0] == 1 for _, h in R) / len(R), "(exact 1/7 = 0.1429)")
    import numpy as np
    for th in (0.25, 0.5):
        wt = lambda dh: 2.0 ** (1 + (1 + th) * dh)
        for TT in (4, 8, T):
            m = sum(math.prod(wt(d) for d in h[:TT]) for _, h in R) / len(R); print(f"theta {th} T {TT}: moment {m:.4f}, per tick {m ** (1 / TT):.4f}")
        S = sorted({s for p, _ in R for s in p}); ix = {s: i for i, s in enumerate(S)}; n = len(S)
        c1 = collections.Counter(); c2 = collections.Counter(); c3 = collections.Counter()
        for p, _ in R:
            for t in range(len(p) - 1):
                c1[p[t], p[t + 1]] += 1
                if t >= 1: c2[p[t - 1], p[t], p[t + 1]] += 1
                if t >= 2: c3[p[t - 2], p[t - 1], p[t], p[t + 1]] += 1
        def w(s): L = s if s <= M else (s - M - 1); return wt(1 if L % 3 == 0 else -2)
        A = np.zeros((n, n)); tot = collections.Counter()
        for (a, b), c in c1.items(): tot[a] += c
        for (a, b), c in c1.items(): A[ix[a], ix[b]] = w(a) * c / tot[a]
        r1 = max(abs(np.linalg.eigvals(A)))
        def worst(cn, depth, floor):
            tt = collections.Counter()
            for key, c in cn.items(): tt[key[:-1]] += c
            B = np.zeros((n, n))
            for key, c in cn.items():
                if tt[key[:-1]] >= floor: B[ix[key[-2]], ix[key[-1]]] = max(B[ix[key[-2]], ix[key[-1]]], w(key[-2]) * c / tt[key[:-1]])
            return max(abs(np.linalg.eigvals(B))), B.sum(1).max() / 1
        r2, _ = worst(c2, 1, 500); r3, _ = worst(c3, 2, 500)
        print(f"theta {th}: summary states {n} | first-order chain radius {r1:.4f} | worst case over previous summary {r2:.4f} | over previous two {r3:.4f}", flush=True)
    # diagnostics: chain prediction of the moment, and radius by time step
    th = 0.25; wt = lambda dh: 2.0 ** (1 + (1 + th) * dh)
    def w(s): L = s if s <= M else (s - M - 1); return wt(1 if L % 3 == 0 else -2)
    p0 = np.zeros(n)
    for p, _ in R: p0[ix[p[0]]] += 1 / len(R)
    wv = np.array([w(s) for s in S]); P = A / wv[:, None]
    for TT in (2, 4, 8):
        v = p0.copy(); tot_ = 0
        for t in range(TT): v = (v * wv) @ P if t < TT - 1 else v * wv
        print("theta 0.25 T", TT, "first-order chain predicts moment", round(v.sum(), 4))
    for t0 in (0, 1, 2, 4, 8, 10):
        c = collections.Counter(); tt = collections.Counter()
        for p, _ in R: c[p[t0], p[t0 + 1]] += 1; tt[p[t0]] += 1
        B = np.zeros((n, n))
        for (a, b), k in c.items(): B[ix[a], ix[b]] = w(a) * k / tt[a]
        g = sum(1 for p, _ in R if (p[t0] if p[t0] <= M else p[t0] - M - 1) % 3 == 0) / len(R)
        print("step", t0, "share of tops at a G state", round(g, 4), "radius of the one-step table at this step", round(max(abs(np.linalg.eigvals(B))), 4))
