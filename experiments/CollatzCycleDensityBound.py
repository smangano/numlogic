"""Verify the least denominator in the odd-density window for cycle minima >= 2^71.

Run with python3 CollatzCycleDensityBound.py. The input 2^71 comes from
Barina's convergence verification (DOI 10.1007/s11227-025-07337-0).
"""

from fractions import Fraction


def log_bounds(value):
    """Enclose log(value) for a rational value > 1 using the atanh series."""
    value = Fraction(value)
    z = (value - 1) / (value + 1)
    if not 0 < z < 1:
        raise ValueError("The logarithm argument must exceed one")
    terms = 120
    z_squared = z * z
    power = z
    total = Fraction(0)
    for i in range(terms):
        total += power / (2 * i + 1)
        power *= z_squared
    # All omitted terms are positive. Replacing their denominators by the
    # smallest one gives a geometric upper bound for the remaining sum.
    lower = 2 * total
    tail = 2 * power / ((2 * terms + 1) * (1 - z_squared))
    return lower, lower + tail


def main():
    limit = 2**71
    log2_lo, log2_hi = log_bounds(2)
    log3_lo, log3_hi = log_bounds(3)
    log_limit_lo, log_limit_hi = log_bounds(3 + Fraction(1, limit))

    # L = log(2)/log(3+1/limit), U = log(2)/log(3). Both divisors are positive.
    lower_lo, lower_hi = log2_lo / log_limit_hi, log2_hi / log_limit_lo
    upper_lo, upper_hi = log2_lo / log3_hi, log2_hi / log3_lo
    left = Fraction(6_586_818_670, 10_439_860_591)
    right = Fraction(65_470_613_321, 103_768_467_013)
    a, b = left.numerator, left.denominator
    c, d = right.numerator, right.denominator
    if b * c - a * d != 1:
        raise ArithmeticError("The proposed Farey neighbors have determinant other than one")
    mediant = Fraction(a + c, b + d)
    if not left < lower_lo < lower_hi < mediant < upper_lo < upper_hi < right:
        raise ArithmeticError("The exact logarithm enclosures failed to certify the ordering")

    # For a/b < p/q < c/d, q = b*(c*q-d*p) + d*(b*p-a*q) >= b+d.
    # The mediant belongs to [L,U), so this lower bound is attained.
    print(f"Verified {left} < L < {mediant} < U < {right} for X = 2^71.")
    print(f"Farey neighbor denominators are {b:,} and {d:,}.")
    print(f"The least denominator in [L,U) is {mediant.denominator:,}.")


if __name__ == "__main__":
    main()
