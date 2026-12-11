"""Exact checks for the zero-tail growth note. Run with Python 3.9 or later."""

from itertools import product
from math import comb
from CollatzMinimumSeed import step


def determinant(rows, prime):
    """Determinant mod a prime. A nonzero value also certifies rank over Q."""
    a = [[entry % prime for entry in row] for row in rows]
    det = 1
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            det = -det
        det = det * a[j][j] % prime
        inverse = pow(a[j][j], -1, prime)
        for i in range(j + 1, len(a)):
            mult = a[i][j] * inverse % prime
            for col in range(j, len(a)):
                a[i][col] = (a[i][col] - mult * a[j][col]) % prime
    return det


def shifted(y, g):
    return y + ((5 if y % 2 else 7) if g else 1)


def check_trajectory(x, n, g):
    """Compute the scaled forcing and independently check both identities."""
    y, scale, odd, correction = x, 1, 0, 0
    forcing, fast = [], True
    for i in range(n):
        t = step(y, g)
        if y % 2:
            b = scale * (5 if g and y % 4 == 3 else 1)
            next_scale = 2 * scale
            correction *= 3
            odd += 1
        else:
            b = 0
            next_scale = 6 * scale
            correction += (1 if not g else 7 if y % 4 == 0 else 3) << i
        assert next_scale * t == 3 * scale * y + b
        assert shifted(t, g) << (i + 1) == 3**odd * shifted(x, g) + correction
        fast &= 3 * odd >= 2 * (i + 1)
        forcing.append(b)
        y, scale = t, next_scale
    return y, odd, forcing, fast


def check_pairs(length):
    """Construct all binary choices by inverting the congruence modulo 8^length."""
    seen = set()
    for digits in product(range(2), repeat=length):
        c = 0
        for i, digit in enumerate(digits):
            c = 9*c + digit*8**i
        modulus = 8**length
        w = (-c * pow(9**length, -1, modulus) - 3) % modulus + 3
        assert w not in seen
        seen.add(w)
        x = 2*w - 5
        z = 3*x - 2
        for e in digits:
            assert (9*w+e) % 8 == 0
            w = (9*w+e)//8
            for _ in range(3):
                x, z = step(x, False), step(z, True)
            assert (x, z) == (2*w-5, 6*w-17)
    return min(seen)


def main():
    for g, n in [(False, 54), (True, 34)]:
        y, odds, b, fast = check_trajectory(27, n, g)
        r = n//2
        det = determinant([b[i:i+r] for i in range(r)], 1009)
        assert fast and det
        assert (y, odds) == ((188, 23) if g else (244, 36))
        print(f"{'G' if g else 'T'}  x=27  n={n}  odds={odds}  "
              f"endpoint={y}  order>={r}  det mod 1009={det}")
        for k in range(2, 129):
            x = 2**(2*k) - (5 if g else 1)
            _, _, b, fast = check_trajectory(x, 3*k, g)
            m = 2*k - int(g)
            assert fast and all(b[i] == (5 if g else 1) << i for i in range(m))
            assert b[m] != 2*b[m-1]
    for g in [False, True]:
        for x in range(1, 4097):
            check_trajectory(x, 64, g)
    print("Both scaled identities hold through 64 clocks for seeds 1 through 4096.")
    print("Least w at 12 aligned pairs:", check_pairs(12))
    # On an infinite path, all multisets of at most 7 indices from 0..55
    # give different sums, each at most 7*w[55].
    numer = (comb(63, 7) + 6) * 8**55
    denom = 7 * 9**55
    lower = (numer + denom - 1) // denom - 1
    assert lower == 121464
    print("Counting bound on an infinite aligned path: w >= ", lower, sep="")


if __name__ == "__main__":
    main()
