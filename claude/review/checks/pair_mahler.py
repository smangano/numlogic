"""Independent checks for the aligned-pair ("unresolved special case") system.

1. Aligned pairs (1,2)/(2,1) from odd y  <=>  w=(y+5)/2 is 0 or 7 mod 8, and w' = ceil(9w/8).
2. Short gaps only (all odd-to-odd gaps in {1,2})  <=>  no odd iterate is 5 mod 8.
3. Mahler form: along a path, || (xi/8) (9/8)^i || <= 1/9, xi = lim w_i (8/9)^i.
4. Dubickas' unconditional constant for 9/8 versus the 1/9 that the special case needs.
"""
from fractions import Fraction as F

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def gaps(y, count):
    """First `count` odd-to-odd gaps (in shortcut steps) starting from odd y."""
    out = []
    for _ in range(count):
        g, y = 1, T(y)
        while y % 2 == 0:
            y, g = T(y), g + 1
        out.append(g)
    return out, y

# --- 1. pair rule in the w coordinate -------------------------------------
bad = 0
for w in range(3, 200000):
    y = 2 * w - 5
    (g1, g2), y2 = gaps(y, 2)
    aligned = (g1, g2) in ((1, 2), (2, 1))
    if aligned != (w % 8 in (0, 7)):
        bad += 1
    if aligned:
        e = 0 if (g1, g2) == (1, 2) else 1
        assert e == (1 if w % 8 == 7 else 0)
        w2 = (y2 + 5) // 2
        assert 8 * w2 == 9 * w + e and w2 == -(-9 * w // 8)
print("1. pair rule <=> w mod 8 in {0,7}, w' = ceil(9w/8): mismatches =", bad)

# --- 2. short gaps <=> avoid 5 mod 8 ---------------------------------------
bad = 0
for y in range(3, 200001, 2):
    (g,), _ = gaps(y, 1)
    if (g >= 3) != (y % 8 == 5):
        bad += 1
print("2. gap >= 3  <=>  y = 5 mod 8: mismatches =", bad)

# --- 3. the 40-pair witness and the Mahler-type inequality -----------------
x = 2234473420525041492608891          # README / CollatzPairTests.forty
g, _ = gaps(x, 84)
pairs = [(g[2 * i], g[2 * i + 1]) for i in range(42)]
n = 0
while pairs[n] in ((1, 2), (2, 1)):
    n += 1
print("3. aligned pairs from the README witness:", n, "(next pair is", pairs[n], ")")
w = [(x + 5) // 2]
e = []
for i in range(n):
    e.append(1 if w[-1] % 8 == 7 else 0)
    assert w[-1] % 8 in (0, 7)
    w.append((9 * w[-1] + e[-1]) // 8)
print("   w_n mod 8 at the stop:", w[n] % 8, " (needs 0 or 7 to continue)")
# xi is only determined up to the unknown future; use the two extreme futures.
lo = F(w[n]) * F(8, 9) ** n            # all later labels 0
hi = F(w[n] + 1) * F(8, 9) ** n        # all later labels 1
worst = F(0)
for xi in (lo, hi):
    for i in range(n):
        t = xi / 8 * F(9, 8) ** i
        d = abs(t - round(t))
        worst = max(worst, d)
print("   max_i ||(xi/8)(9/8)^i|| over i<%d: %.6f  (bound 1/9 = %.6f)" % (n, worst, 1 / 9))
assert worst <= F(1, 9)

# --- 4. Dubickas' constant --------------------------------------------------
def dubickas(p, q, terms=60):
    X = F(q, p)
    Tm = F(1)
    for m in range(terms):
        Tm *= 1 - X ** (2 ** m) if 2 ** m < 4000 else 1
    return float((1 - (1 - X) * Tm) / (2 * q))
print("4. Dubickas bound: every xi != 0 has limsup ||xi (p/q)^n|| >= c(p,q)")
print("   c(3,2) = %.6f (published 0.238117)" % dubickas(3, 2))
print("   c(9,8) = %.6f ; special case needs sup <= 1/9 = %.6f ; ratio %.3f"
      % (dubickas(9, 8), 1 / 9, (1 / 9) / dubickas(9, 8)))

# --- 5. survival statistics: how long do seeds below 8^m last? -------------
def survive(w):
    k = 0
    while w % 8 in (0, 7):
        w = (9 * w + (1 if w % 8 == 7 else 0)) // 8
        k += 1
    return k
import math
print("5. longest survival among 3 <= w < 8^m (random model predicts about 1.5 m):")
for m in range(2, 9):
    best = max((survive(w), w) for w in range(3, 8 ** m))
    print("   m=%d  max pairs=%2d  ratio=%.2f  argmax w=%d" % (m, best[0], best[0] / m, best[1]))
