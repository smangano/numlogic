"""Exact spot checks for the two-machine minimum-seed argument.

Run with python3 CollatzMinimumSeed.py. Horizons in the table count
completed odd-to-odd gaps. The paired collision uses shortcut clocks.
All comparisons determining a seed or rank use integer arithmetic.
"""

from itertools import count
from math import comb


def step(x, g):
    if x % 2 == 0:
        return x // 2
    return (3 * x + (5 if g and x % 4 == 3 else 1)) // 2


def odd_step(x, g):
    u = 3 * x + (5 if g and x % 4 == 3 else 1)
    a = (u & -u).bit_length() - 1
    return u >> a, a


def survival_records(g, last):
    """First seed that stays at least as high for n complete gaps.

    Every intermediate even state exceeds the following odd state.
    An even start greater than one drops on the first clock.
    """
    found = 0
    for seed in count(3, 2):
        x, clocks, states = seed, [], {seed}
        while len(clocks) < last:
            x, a = odd_step(x, g)
            if x < seed:
                break
            clocks.append(a + (clocks[-1] if clocks else 0))
            states.add(x)
            if len(clocks) > found:
                found += 1
                yield found, seed, clocks.copy(), len(states) == found + 1
        if found == last:
            return


def rank(clocks):
    """Largest r with ≥ r multipliers M_i ≤ r^(26/25), 1 ≤ i ≤ n."""
    terms = [(3 ** (25 * i), 25 * s) for i, s in enumerate(clocks, 1)]
    for r in range(len(terms), 0, -1):
        bound = r**26
        if sum(u <= bound << v for u, v in terms) >= r:
            return r
    return 0


def check_links():
    # All exits and loops tested directly, including the odd gap lengths.
    for x in range(1, 1 << 18, 2):
        z, a = odd_step(x, False)
        phi = 3*x-2
        psi = 6*x-1
        if a <= 2:
            assert odd_step(phi, True) == (3*z-2, a)
        if a == 4:
            assert odd_step(phi, True) == (6*z-1, 3)
        if a == 3:
            assert odd_step(psi, True) == (6*z-1, 3)
        if a == 1:
            assert odd_step(psi, True) == (3*z-2, 2)


def check_collision():
    for h in (0, 1, 100, 2**200 + 1):
        x = 49_617_665_019 + (h << 36)
        end = 135_948_785_795 + 2 * 3**23 * h
        for g in (False, True):
            for seed in (x, x+4):
                y = start = 3*seed-2 if g else seed
                odd = 0
                for j in range(1, 36):
                    odd += y % 2
                    y = step(y, g)
                    assert y > start and 3**odd > 2**j
                assert odd == 23 and y == (3*end-2 if g else end)


def balanced(ones, twos, word=()):
    """Equal totals, with at least as many ones as twos in each prefix."""
    if not twos:
        yield word
    if ones:
        yield from balanced(ones-1, twos, word+(1,))
    if twos > ones:
        yield from balanced(ones, twos-1, word+(2,))


def check_fast_words(m):
    """Check the full-rate obstruction by constructing both actual orbits."""
    residues = set()
    for word in balanced(m, m):
        c = s = 0
        for i, a in enumerate(word, 1):
            c = 3*c + (1 << s)
            s += a
            assert 2*s <= 3*i
        # Solve 3^(2m) x + c = 2^s (mod 2^(s+1)) for the initial odd x.
        modulus = 1 << (s+1)
        x = ((2**s-c) * pow(3**(2*m), -1, modulus)) % modulus
        # One lift suffices here. Check the entire path, including distinctness.
        x += modulus
        y, z, seen = x, 3*x-2, {x}
        for a in word:
            y, u = odd_step(y, False)
            z, v = odd_step(z, True)
            assert u == v == a and z == 3*y-2 and y > x and y not in seen
            seen.add(y)
        residues.add(y % 3**(2*m))
    assert len(residues) == comb(2*m, m)//(m+1)
    print(f"{2*m} gaps, {len(residues):,} balanced words, as many distinct ternary residues")


def check_multiplier_band(n):
    """Construct the exact short word whose multipliers all lie in [1, 2]."""
    power, c, s = 1, 0, 0
    gaps = []
    for _ in range(n):
        c = 3*c + (1 << s)
        power *= 3
        t = power.bit_length() - 1
        gaps.append(t-s)
        s = t
    modulus = 1 << (s+1)
    x = ((2**s-c) * pow(power, -1, modulus)) % modulus
    y, z = x, 3*x-2
    for a in gaps:
        y, u = odd_step(y, False)
        z, v = odd_step(z, True)
        assert u == v == a and z == 3*y-2 and y > x
    assert n < 26_244 or n < 108*x
    print(f"Multiplier band, {n:,} gaps, least T seed has {x.bit_length():,} bits")


def main():
    check_links()
    check_collision()
    check_fast_words(10)
    check_multiplier_band(26_244)
    print("n    T minimum   rank    G minimum   rank")
    sample = range(10, 141, 10)
    t = survival_records(False, max(sample))
    g = survival_records(True, max(sample))
    for (n, x, cx, dx), (m, y, cy, dy) in zip(t, g):
        assert m == n and dx and dy
        if n in sample:
            print(f"{n:3d}  {x:10d}   {rank(cx):4d}   {y:10d}   {rank(cy):4d}", flush=True)


if __name__ == "__main__":
    main()
