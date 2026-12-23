"""Independent checks for PR 46 (13814 invariant, board 2026-12-23 01:22 UTC),
using the scanner in claude/machines/show.py."""
import sys
from collections import Counter
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(13814, 3)
F = lambda x: step(T, 3, x)


def has(x, pat, n):
    """Does the n-bit pattern occur in ordinary binary of x0 with leading zero padding?"""
    y = x << 1                       # restore the discarded zero at the right
    for i in range(y.bit_length() + 1):
        if (y >> i) & ((1 << n) - 1) == pat: return True
    return False

ok1 = lambda x: not has(x, 0b1100, 4)
ok2 = lambda x: ok1(x) and not has(x, 0b001000, 6)


def B(w, q=1):
    """Raw scan from state q: no deletion, flush until silent."""
    v, i = 0, 0
    while w or i < 40:
        q, o = T[q, w & 1]; v |= o << i; w >>= 1; i += 1
        if not w and i > 39: break
    return v

N = 1 << 15
img = {F(x) for x in range(1 << 17)}
print("image test (avoid 1100) wrong for x below 2^12:", sum((x in img) != ok1(x) for x in range(1 << 12)))
img2 = {F(F(x)) for x in range(1 << 18)}
print("two-tick outputs below 2^15 containing 001000:", sum(1 for x in img2 if x < N and has(x, 0b001000, 6)))
print("combined condition not forward closed at:", [x for x in range(1 << 17) if ok2(x) and not ok2(F(x))][:5])
print("49 ->", F(49), " 25 ->", F(25))
bad = 0
for a in range(0, 12):
    for w in range(1 << 11):
        H = lambda a, w: (1 + 4 * w) << a
        if F(F(H(a + 2, w))) != H(a, B(B(w))): bad += 1
print("F^2(H(a+2,w)) = H(a,B(B(w))) failures:", bad)
bad = 0
for s in range(1, 1 << 14):
    x = F(F(s))
    for t in range(40):
        if x:
            k = (x & -x).bit_length() - 1; odd = x >> k
            if k >= 2:
                y = F(F(x)); k2 = (y & -y).bit_length() - 1
                if odd % 8 != 5 or k2 != k - 2 or (y >> k2) % 32 != 29: bad += 1
        x = F(x)
print("orbit_front failures:", bad)

# does the remainder recreate low zeros, and how many?
cycles, worst, gain, tz = Counter(), 0, 0, 0
stat = {}
for s in range(1, 1 << 16):
    seen, x, t = {}, s, 0
    while x not in seen and t < 4000:
        seen[x] = t; x = F(x); t += 1
    assert x in seen
    cyc = [y for y, u in seen.items() if u >= seen[x]]
    m = min(cyc)
    if m not in cycles:
        z = max(((y & -y).bit_length() - 1) if y else 0 for y in cyc)
        stat[m] = (len(cyc), max(y.bit_length() for y in cyc), z)
    cycles[m] += 1
    worst = max(worst, seen[x]); gain = max(gain, max(y.bit_length() for y in seen) - s.bit_length())
print("seeds below 2^16: all repeat | cycles:", len(cycles), "| longest transient:", worst, "| largest width gain:", gain)
print("cycle least element: (period, max width, most trailing zeros on the cycle)")
for m in sorted(stat): print("  ", m, stat[m], "basin", cycles[m])

# by seed width: longest transient, last tick with three or more trailing zeros, most trailing zeros after tick n
print("width n | longest transient | last tick with >= 3 trailing zeros | most trailing zeros seen at ticks >= n | period-6 from tick")
tzc = lambda y: ((y & -y).bit_length() - 1) if y else 0
for n in range(4, 19):
    tr = last = mz = 0
    rng = range(1 << (n - 1), 1 << n) if n <= 16 else range((1 << (n - 1)) + 1, 1 << n, 13)
    for s in rng:
        o = [s]
        for _ in range(8 * n + 40): o.append(F(o[-1]))
        t = 0
        while o[t] != o[t + 6]: t += 1
        tr = max(tr, t)
        for u, y in enumerate(o):
            z = tzc(y)
            if z >= 3: last = max(last, u)
            if u >= n: mz = max(mz, z)
    print(n, tr, last, mz)
