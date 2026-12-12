"""Finite-horizon check of the dictionary between the aligned-pair map and nearest-integer sequences.

z-form:  z odd, sigma = +-1 with z = sigma (mod 16),  z' = (9z - sigma)/8      (z = 2w+1)
k-form:  k = (z - sigma)/16 = nearest integer to eta*(9/8)^n,  8k' = 9k + delta,
         delta = (sigma - sigma')/2 in {-1,0,1}, nonzero deltas alternating in sign.
"""
def zpath(z, n):
    out = []
    for _ in range(n):
        r = z % 16
        if r == 1: s = 1
        elif r == 15: s = -1
        else: return None
        out.append((z, s)); z = (9 * z - s) // 8
    return out

def kpaths(k, s, n):
    """All k-form continuations of length n from (k, current sign s): returns True if one exists.
    Rule: delta = 0 keeps the sign; delta = s flips it (so nonzero deltas alternate)."""
    if n == 0:
        return True
    r = (9 * k) % 8
    ok = False
    if r == 0:                                   # delta = 0
        ok = ok or kpaths(9 * k // 8, s, n - 1)
    if (9 * k + s) % 8 == 0:                     # delta = s, sign flips
        ok = ok or kpaths((9 * k + s) // 8, -s, n - 1)
    return ok

N = 6
mism = 0
for z in range(-40000, 40001):
    if z % 2 == 0:
        continue
    a = zpath(z, N + 1) is not None
    r = z % 16
    if r in (1, 15):
        s = 1 if r == 1 else -1
        b = kpaths((z - s) // 16, s, N)
    else:
        b = False
    # z-form with N+1 steps  <=>  k-form with N steps starting from the right sign
    if a != b:
        mism += 1
print("z-form (N+1 steps) vs k-form (N steps): mismatches =", mism)

# two-arc property on every surviving seed below 8^7 (exact rationals, extreme futures)
from fractions import Fraction as F
worst = F(0); count = 0
for w in range(3, 8 ** 7):
    if w % 8 not in (0, 7):
        continue
    z = 2 * w + 1
    p = []
    while z % 16 in (1, 15):
        s = 1 if z % 16 == 1 else -1
        p.append((z, s)); z = (9 * z - s) // 8
    n = len(p)
    if n < 8:
        continue
    count += 1
    for zeta in (F(z - 1) * F(8, 9) ** n, F(z + 1) * F(8, 9) ** n):   # r_n in [-1,1]
        for i, (zi, si) in enumerate(p):
            y = zeta * F(9, 8) ** i / 16
            y -= round(y)
            assert (0 <= y <= F(1, 9)) if si == 1 else (-F(1, 9) <= y <= 0), (w, i, y, si)
            worst = max(worst, abs(y))
print("two-arc property verified on", count, "seeds with >= 8 pairs; max |y| =", float(worst))
