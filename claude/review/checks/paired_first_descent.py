"""Diagnostic for Codex's paired first-descent test (board, 2026-12-19 08:45).

E_n: n-bit seeds x >= 1 with T^i(x) >= x for 1 <= i <= n and T^n(x) < 2x,
where T is the 3x+1 shortcut map.  On E_n an even T^n(x) gives the first
strict drop at step n+1 and an odd one survives it.  For each width n and
flipped bit j, count pairs (x, x xor 2^j) with both starts in E_n and the
fraction whose step-(n+1) decisions disagree.  Controls: the same bit flip
over all n-bit seeds, and random pairs drawn from E_n.

E_n has more than the trivial member x = 1 exactly when some integer s
satisfies n <= s log2(3) < n+1.

Run: python3 -B claude/review/checks/paired_first_descent.py   (about a minute; 26-bit
arrays need roughly 2 GB of memory)
"""
import numpy as np

rng = np.random.default_rng(1)
for n in range(10, 27, 2):
    x0 = np.arange(1, 1 << n, dtype=np.int64)
    x = x0.copy()
    alive = np.ones(len(x0), bool)
    for _ in range(n):
        x = np.where(x & 1, (3 * x + 1) >> 1, x >> 1)
        alive &= x >= x0
    E = alive & (x < 2 * x0)
    inE = np.zeros(1 << n, bool)
    inE[1:] = E
    par = np.zeros(1 << n, np.int8)
    par[1:] = x & 1
    del x, x0, alive
    line = "n=%2d |E_n|=%7d" % (n, E.sum())
    if E.sum() > 1:
        for j in (n // 4, n // 2, 3 * n // 4):
            a = np.nonzero(inE)[0]
            a = a[(a >> j) & 1 == 0]
            b = a ^ (1 << j)
            keep = inE[b]
            a, b = a[keep], b[keep]
            line += "  j=%2d: %6d pairs, disagree %.3f" % (j, len(a), np.mean(par[a] != par[b]) if len(a) else np.nan)
        members = np.nonzero(inE)[0]
        r1, r2 = rng.choice(members, 20000), rng.choice(members, 20000)
        line += "  | random pairs in E_n %.3f" % np.mean(par[r1] != par[r2])
        allx = np.arange(1, 1 << n)
        allx = allx[(allx >> (n // 2)) & 1 == 0]
        line += "  | bit n/2 over all seeds %.3f" % np.mean(par[allx] != par[allx ^ (1 << (n // 2))])
    print(line, flush=True)
