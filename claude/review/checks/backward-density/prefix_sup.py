"""Narrower test of the backward density proposal (board, 27 Dec ~22:00 UTC, item 5).
State = first K bits of the top (top bit 1). Model: the bits below the prefix are fresh uniform bits at every move ("fresh tail").
This is NOT a rigorous bound (the true tail is conditioned by earlier moves); it asks whether a K-bit prefix carries the drift at all:
does the weighted chain reproduce the exact moments of notes/1494-speed.md section 9 (0.83 and 0.86 at 8 ticks for theta = 1/4, 1/2)
and does its spectral radius settle below 1 as K grows?
Weighted table A[u][u'] = sum over E fresh bits of 2^-E * 2^(1+(1+theta) dh) [next prefix = u'].   python3 prefix.py K E"""
import sys, numpy as np
from multiprocessing import Pool
K, E = int(sys.argv[1]), int(sys.argv[2])
def step(cur):
    z = len(cur) - 1
    while z >= 0 and cur[z] == 1: z -= 1
    if z < 0: return None
    img = []; r = 0
    for d in range(z - 1, -1, -1):
        r = r + 1 if cur[d + 1] == 1 else 0
        img.append(cur[d] ^ (1 if r % 3 else 0))
    img.reverse(); L = 0
    while cur[L] == 1: L += 1
    nxt, dh = (([1] + img), -2) if L % 3 else (img[2:], 1)
    return (nxt[:K], dh) if len(nxt) >= K else None
def rows(u):
    out = {}; miss = 0
    pre = [(u >> (K - 1 - i)) & 1 for i in range(K)]
    for t in range(1 << E):
        r = step(pre + [(t >> (E - 1 - i)) & 1 for i in range(E)])
        if r is None: miss += 1; continue
        v = int(''.join(map(str, r[0])), 2); out[v, r[1]] = out.get((v, r[1]), 0) + 1
    return u, out, miss
if __name__ == "__main__":
    U = range(1 << (K - 1), 1 << K)
    with Pool(4) as p: R = p.map(rows, U, chunksize=64)
    n = 1 << K; miss = sum(m for _, _, m in R) / (len(U) * (1 << E))
    src = np.array([u for u, o, _ in R for _ in o]); dst = np.array([v for _, o, _ in R for (v, dh) in o]); dh = np.array([d for _, o, _ in R for (v, d) in o])
    pr = np.array([c / ((1 << E) - m) for _, o, m in R for c in o.values()]); import os
    if os.environ.get("SUP"): pr = np.ones(len(pr))
    bad = int((dst < (1 << (K - 1))).sum())
    line = f"K {K} E {E}: undecided mass {miss:.5f}, transitions {len(src)}, into a state without leading 1: {bad}"
    for th, exact8 in ((0.25, 0.83), (0.5, 0.86)):
        val = pr * 2.0 ** (1 + (1 + th) * dh)
        mv = lambda x: np.bincount(src, weights=val * x[dst], minlength=n)        # A x
        vm = lambda x: np.bincount(dst, weights=val * x[src], minlength=n)        # x A
        x = np.zeros(n); x[1 << (K - 1):] = 1.0 / len(U); m8 = None
        for t in range(1, 13):
            x = vm(x)
            if t == 8: m8 = x.sum()
        y = np.ones(n); rho = 0
        for _ in range(400): y2 = mv(y); rho = y2.sum() / y.sum(); y = y2 / y2.sum()
        line += f" | theta {th}: 8-tick moment {m8:.4f} (exact {exact8}), radius {rho:.4f}"
    print(line, flush=True)
