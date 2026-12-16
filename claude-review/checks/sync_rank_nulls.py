"""Null models for the synchronous-ranking barrier (Claude, bad-cop reply 2026-12-16).

(1) The two ingredients of the barrier for T(x) = (a x + 1)/2 on odd x, x/2 on even x:
    the lift  T^t(H 2^W - c) = a^s H 2^(W-t) - m_t  and growth of a^s / 2^t along the
    orbit of -c.  Checked for a = 3 and a = 5 alike, and shown to FAIL for a = 1.
(2) 3x-1: the shadow of H 2^W - c is the 3x+1 orbit of +c, whose multiplier 3^s/2^t
    tends to 0, so the same construction gives no rising excursion.
(3) x+1: numeric order is a ranking, decreasing at every step above 1.
    python3 -B claude-review/checks/sync_rank_nulls.py
"""
from fractions import Fraction


def T(x, a, c=1):
    return (a*x+c)//2 if x & 1 else x//2


def multiplier(a, c0, const, ticks):
    """a^s / 2^t along the orbit of -c0 under (a x + const)/2."""
    x, s = -c0, 0
    for t in range(ticks):
        s += x & 1
        x = T(x, a, const)
    return Fraction(a**s, 2**ticks), x, s


for a in (3, 5):
    for c in (1, 2, 3, 5, 7, 11, 27):
        for H in (1, 3, 9):
            W = 60
            x, y, s = H*2**W - c, -c, 0
            for t in range(W):
                s += y & 1
                x, y = T(x, a), T(y, a)
                assert x == a**s * H * 2**(W-t-1) + y and y < 0
        m, _, _ = multiplier(a, c, 1, 8000)
        assert m > 2**40, (a, c)
    print(f"{a}x+1: lift exact for 60 ticks; multiplier along every tested negative orbit exceeds 2^40 by tick 8000")
for c in (1, 2, 3, 5, 7, 11, 27):
    m, _, _ = multiplier(1, c, 1, 400)
    assert m < 2**-300
print("x+1: multiplier tends to 0 (no excursion); numeric order ranks it:",
      all(T(x, 1) < x for x in range(2, 10**5)))
for c in (1, 2, 3, 5, 7, 11, 27):
    m, _, _ = multiplier(3, c, -1, 400)      # 3x-1 on -c  =  minus (3x+1 on +c)
    assert m < 2**-60, c
print("3x-1: multiplier along the shadow of H*2^W - c tends to 0 for every tested c")
