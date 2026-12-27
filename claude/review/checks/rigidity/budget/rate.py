"""Extra branches per tick when a reader keeps only m states at cut k: sum over classes of (share of prefixes) * (other classes in its block).
For given block sizes the cheapest reader puts the heaviest classes in the smallest blocks, so the best partition is contiguous in weight order."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pairs'))
from cols import classes
def best(k):
    cl = sorted(classes(k).values(), key=len, reverse=True); p = [len(c) / 2 ** k for c in cl]; n = len(p)
    pre = [0]
    for x in p: pre.append(pre[-1] + x)
    cost = [[0.0] + [9e9] * n]; cut = [[0] * (n + 1)]
    for m in range(1, n + 1):
        row, c = [9e9] * (n + 1), [0] * (n + 1); row[0] = 9e9
        for j in range(m, n + 1): row[j], c[j] = min((cost[-1][i] + (pre[j] - pre[i]) * (j - i - 1), i) for i in range(m - 1, j))
        cost.append(row); cut.append(c)
    return cl, cost, cut
def blocks(k, m, cl, cut):
    j, out = len(cl), []
    for t in range(m, 0, -1): i = cut[t][j]; out.append(cl[i:j]); j = i
    return out[::-1]
if __name__ == '__main__':
    for k in range(2, 13):
        cl, cost, cut = best(k); n = len(cl); f = [cost[m][n] for m in range(n + 1)]
        need = {b: next(m for m in range(1, n + 1) if f[m] <= b) for b in (.05, .024, .016, .005)}
        print(f"cut {k}: {n} classes, heaviest {len(cl[0])/2**k:.3f}, one prefix pair adds {2.0**(1-k):.4f}; least added by 2, 4, 8, 16 states:", [round(f[m], 3) if m <= n else None for m in (2, 4, 8, 16)], "| states needed to stay under .05/.024/.016/.005:", list(need.values()), flush=True)
        for m in range(1, n + 1):
            if k in (6, 7, 8, 9, 10): open(f'part_{k}_{m}.txt', 'w').write(f"{f[m]:.5f} {m} " + ' '.join(f"{L} {b} {c}" for b, B in enumerate(blocks(k, m, cl, cut)) for c, C in enumerate(B) for L in C) + '\n')
