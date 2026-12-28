"""Paired reading of the M15 scoring table (PR 116, orbit-evolution-lab/milestones/M15-scoring.md): CPU seconds per presentation.
Run: python3 claude/review/checks/m15-13814/paired.py"""
from math import log, exp, sqrt, comb
rand = [27.00, 10.51, 13.15, 1.47, 5.27, 10.88, 34.40, 11.88]
gm   = [3.71, 5.89, 5.98, 3.51, 2.78, 12.54, 4.64, 11.77]
lazy = [3.35, 5.32, 5.59, 3.16, 2.34, 11.19, 4.05, 10.58]
for name, v in (("gain and motion", gm), ("deferred tables", lazy)):
    L = [log(r / x) for r, x in zip(rand, v)]; n = len(L); m = sum(L) / n; s = sqrt(sum((a - m) ** 2 for a in L) / (n - 1)); t = m / (s / sqrt(n))
    wins = sum(a > 0 for a in L); sign = 2 * sum(comb(n, k) for k in range(wins, n + 1)) / 2 ** n
    print(f"{name}: faster than random on {wins} of {n}; sign test two-sided p = {min(1, sign):.2f}; geometric mean speed-up {exp(m):.2f}; "
          f"t = {t:.2f} on {n-1} degrees of freedom; ratio of totals {sum(rand)/sum(v):.2f}; without presentations 0 and 6: {sum(r for i, r in enumerate(rand) if i not in (0, 6))/sum(x for i, x in enumerate(v) if i not in (0, 6)):.2f}")
print("proposals to proof, totals: random 1,437,336; gain and motion 230,572; ratio %.1f" % (1437336 / 230572), "| proposals per CPU-second: random %.0f, gain and motion %.0f" % (1437336 / 114.55, 230572 / 50.83))
