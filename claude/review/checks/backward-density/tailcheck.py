"""Is the tail really fresh? K-bit prefix chain on true backward runs from uniform 200-bit tops: compare P(u' | u) at step 0 (fresh by construction)
with P(u' | u) at later steps and with P(u' | previous u, u). python3 tailcheck.py K samples"""
import sys, random, collections, numpy as np
from multiprocessing import Pool
K, N = int(sys.argv[1]), int(sys.argv[2]); T = 12
def step(cur):
    z = len(cur) - 1
    while cur[z] == 1: z -= 1
    img = []; r = 0
    for d in range(z - 1, -1, -1):
        r = r + 1 if cur[d + 1] == 1 else 0
        img.append(cur[d] ^ (1 if r % 3 else 0))
    img.reverse(); L = 0
    while cur[L] == 1: L += 1
    return ([1] + img, -2) if L % 3 else (img[2:], 1)
def work(seed):
    rng = random.Random(seed); out = []
    for _ in range(N // 4):
        cur = [1] + [rng.getrandbits(1) for _ in range(200)]; p = []
        for t in range(T + 1):
            p.append(int(''.join(map(str, cur[:K])), 2)); cur, dh = step(cur)
        out.append(p)
    return out
if __name__ == "__main__":
    with Pool(4) as p: R = [x for part in p.map(work, range(4)) for x in part]
    f = collections.Counter(); ft = collections.Counter()
    for p in R: f[p[0], p[1]] += 1; ft[p[0]] += 1
    for lo, hi in ((1, 4), (4, 8), (8, 12)):
        c = collections.Counter(); ct = collections.Counter(); h = collections.Counter(); ht = collections.Counter()
        for p in R:
            for t in range(lo, hi): c[p[t], p[t + 1]] += 1; ct[p[t]] += 1; h[p[t - 1], p[t], p[t + 1]] += 1; ht[p[t - 1], p[t]] += 1
        r1 = [(c[u, v] / ct[u]) / (f[u, v] / ft[u]) for (u, v) in c if ct[u] >= 3000 and f[u, v] >= 300 and c[u, v] >= 300]
        r2 = [(h[a, u, v] / ht[a, u]) / (f[u, v] / ft[u]) for (a, u, v) in h if ht[a, u] >= 3000 and f[u, v] >= 300 and h[a, u, v] >= 300]
        q = lambda r: (round(min(r), 3), round(float(np.median(r)), 3), round(max(r), 3), len(r))
        print(f"K {K} steps {lo}..{hi-1}: ratio to the fresh-tail probability (min, median, max, cases): given u {q(r1)} | given previous u and u {q(r2)}", flush=True)
