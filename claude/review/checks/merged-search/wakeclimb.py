"""Table 1494: do rows written by the top climb like fresh rows?

    python3 -B claude/review/checks/merged-search/wakeclimb.py 30       about 40 s

For every class of n-bit inputs take the row z at tick n (every bit of it was written at the top after the start) and
follow it until its width first drops below its own width, or it closes a cycle.  Prints the tail of that excursion,
weighted by the number of inputs in the class, next to the same tail for all inputs of exactly w bits (from merged.py's
count), for the widths w that most of these rows have.
"""
import math
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import merged


def excursion(z):
    w = z.bit_length()
    best, saved, power, lam = w, z, 1, 0
    while True:
        z = merged.tick(z)
        width = z.bit_length()
        if width < w:
            return best - w
        best = max(best, width)
        if z == saved:
            return best - w
        lam += 1
        if lam == power:
            saved, power, lam = z, power * 2, 0


n = int(sys.argv[1])
fresh = {}                      # w -> counts by height over all inputs of exactly w bits
U = {bytes([0]): 1}
for m in range(1, n + 1):
    W = {}
    for u, c in U.items():
        v = merged.step(u, 1)
        W[v] = W.get(v, 0) + c
    counts = {}
    for v, c in W.items():
        best, _ = merged.fate(v, m)
        counts[best - m] = counts.get(best - m, 0) + c
    fresh[m] = counts
    if m == n:
        wake = {}               # w -> counts by height over the rows at tick n, weighted by inputs
        for v, c in W.items():
            z, _ = merged.rebuild(v, n)
            if z:
                d = wake.setdefault(z.bit_length(), {})
                e = excursion(z)
                d[e] = d.get(e, 0) + c
    for u, c in U.items():
        v = merged.step(u, 0)
        W[v] = W.get(v, 0) + c
    U = W


def tail(counts, top):
    total = sum(counts.values())
    return [sum(c for h, c in counts.items() if h >= k) / total for k in range(top + 1)]


def show(t):
    return " ".join(f"{math.log2(p):6.2f}" if p > 0 else "   -inf" for p in t)


weight = {w: sum(d.values()) for w, d in wake.items()}
total = sum(weight.values())
print(f"n={n}: rows at tick n by width (share of inputs): " + " ".join(f"{w}:{weight[w] / total:.3f}" for w in sorted(weight) if weight[w] / total >= 0.02))
print("log2 P(excursion >= h) for h = 0..10")
for w in sorted(weight):
    if weight[w] / total >= 0.05 and w in fresh:
        print(f"  width {w}: rows written by the top  {show(tail(wake[w], 10))}")
        print(f"  width {w}: all inputs of that width {show(tail(fresh[w], 10))}")
allw, share = {}, sum(weight[w] for w in weight if w in fresh) / total
for w, d in wake.items():
    if w in fresh:
        for h, c in d.items():
            allw[h] = allw.get(h, 0) + c
mix = [sum(weight[w] * tail(fresh[w], 10)[k] for w in weight if w in fresh) / (share * total) for k in range(11)]
print(f"  widths up to {n} ({share:.3f} of the inputs): rows written by the top  {show(tail(allw, 10))}")
print(f"  widths up to {n}, fresh inputs in the same mix of widths:  {show(mix)}")
