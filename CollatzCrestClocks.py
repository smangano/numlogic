"""Exact checks for the two-clock estimates in paper/crest-clocks.tex.

Run with python3 -B CollatzCrestClocks.py. Only the standard library is used.
The finite computations do not establish the asymptotic Subspace Theorem bound.
"""

from argparse import ArgumentParser
from fractions import Fraction


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def log_interval(n, terms=48):
    """Enclose log(n) by power series with a geometric tail, using rationals."""
    z = Fraction(n - 1, n + 1)
    assert 0 < z < 1
    lower = sum(2 * z ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, lower + tail


def verify_log_gap():
    """Certify the unimodular basis and the large-state error inequality."""
    p, q = 10_439_860_591, 6_586_818_670
    u, v = 103_768_467_013, 65_470_613_321
    assert p * v - q * u == 1
    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    assert p * lo2 - q * hi3 > Fraction(1, 10**11)
    assert u * hi2 - v * lo3 < 0
    h = u - 1
    # At most h/2 adjacent pairs, each contributing at most 5/(12 U).
    # The horizon is even. A shorter orbit segment may be extended for
    # counting purposes with zero errors, including at an unpaired end.
    error = (Fraction(5 * h, 6) + 3) / 2**73
    assert h % 2 == 0 and error < Fraction(1, 10**11)
    return h


def relative_cost(x, y):
    """Least integer D with max(x,y) <= D |x-y| for distinct x,y."""
    return 1 + (max(x, y) - 1) // abs(x - y)


def power_gaps():
    """Yield (h,D_h) using only the powers of three bracketing each 2^a."""
    upper = 1
    bound = 2
    h = 0
    yield h, bound
    while True:
        h += 1
        x = 1 << h
        if upper < x:  # 2^h is only twice the preceding target.
            upper *= 3
        assert upper // 3 < x < upper
        bound = max(bound, relative_cost(x, upper // 3), relative_cost(x, upper))
        yield h, bound


def windows(r):
    """Old, improved, and above-start rigidity horizons for a fixed exponent."""
    power = 3**r
    old = (power.bit_length() - 1) // 2
    general = high = 0
    three_h = 1
    for h, d in power_gaps():
        if d * three_h <= power:
            general = h
        if (d + 1) * three_h <= 1 << (h + r):
            high = h
        elif d * three_h > power:
            break  # Both inequalities fail monotonically thereafter.
        three_h *= 3
    return old, general, high


def longest_match(r):
    """Exact longest agreement among starts at clocks 0..r of one crest.

    Agreement of k shortcut parities is equivalent to equality modulo 2^k.
    The last duplicate gives a witness. The next pass certifies maximality.
    """
    x = 3**r - 1
    values = []
    for _ in range(r + 1):
        values.append(x)
        x = step(x)
    if len(set(values)) != len(values):
        raise ValueError("Repeated state in the tested interval")
    bits = 0
    while True:
        seen = {}
        mask = (1 << bits) - 1
        for j, value in enumerate(values):
            key = value & mask
            if key in seen:
                i0, j0 = seen[key], j
                break
            seen[key] = j
        else:
            break
        bits += 1
    x, y = values[i0], values[j0]
    for _ in range(bits - 1):
        assert (x - y) % 2 == 0
        x, y = step(x), step(y)
    assert (x - y) % 2 == 1
    return bits - 1, i0, j0


def trace(r, steps):
    """Count odd departures and find the first descent, if within the cap."""
    n = (1 << r) - 1
    x = 3**r - 1
    s = 0
    first = None
    for t in range(1, steps + 1):
        s += x & 1
        x = step(x)
        if first is None and x < n:
            first = t
    return s, first


def budget_scan(limit, width=12):
    """Test the sufficient 55% criterion, replaying every failure one step at a time."""
    assert 81 * 190**11 < 63**15
    # A w-step word is fixed by the low w bits. Lift its endpoint by
    # 3^s times the unused high part of the input, where s is its odd count.
    table = []
    mask = (1 << width) - 1
    for x in range(mask + 1):
        s = 0
        for _ in range(width):
            s += x & 1
            x = step(x)
        table.append((s, 3**s, x))
    failed = []
    crest_power = 3**5
    for r in range(6, limit + 1):
        crest_power *= 3
        x = crest_power - 1
        s = 0
        chunks, tail = divmod(5 * r, width)
        for _ in range(chunks):
            odds, mul, base = table[x & mask]
            x = mul * (x >> width) + base
            s += odds
        for _ in range(tail):
            s += x & 1
            x = step(x)
        if r <= 128 or 4 * s > 11 * r:
            direct, first = trace(r, 5 * r)
            assert direct == s
            if 4 * s > 11 * r:
                failed.append((r, s, first))
    return failed


def dense_word_example():
    """Realize a high-odd, low-repetition word at a different hard-family index."""
    r = 163  # r(4) = 1 + 2*3^4
    x = 3**r - 1
    prefix = ""
    for _ in range((r - 1).bit_length()):
        prefix += "O" if x & 1 else "E"
        x = step(x)
    n = 5 * r
    count = (n - len(prefix) + 8) // 9
    k = (count - 1).bit_length()
    # Prefer an unused k-bit block ending in 1, otherwise append 0.
    labels = "0" * k
    seen = {labels}
    while len(labels) < count:
        suffix = labels[-(k - 1):]
        bit = "0" if suffix + "1" in seen else "1"
        assert suffix + bit not in seen
        seen.add(suffix + bit)
        labels += bit
    code = {"0": "EEOOOOOOO", "1": "EEOOOEOOO"}
    word = (prefix + "".join(code[b] for b in labels))[:n]
    width = len(prefix) + 9 * k + 8
    assert len({word[t:t + width] for t in range(n - width + 1)}) == n - width + 1
    assert 4 * word.count("O") > 11 * r

    # Recover the initial residue by reversing all branches modulo 2^n.
    modulus = 1 << n
    inv3 = pow(3, -1, modulus)
    residue = 0
    for bit in reversed(word):
        residue = (2 * residue if bit == "E" else (2 * residue - 1) * inv3) % modulus

    def crest(m, w):
        # The order of 3 modulo 2^w is 2^(w-2) for w >= 3.
        exponent = 1 + 2 * pow(3, m, 1 << (w - 2))
        return pow(3, exponent, 1 << w) - 1

    # Even M. After the first six bits, every new decision fixes one bit of M.
    m = 0
    assert crest(m, 6) == residue % 64
    for w in range(7, n + 1):
        target = residue % (1 << w)
        if crest(m, w) != target:
            m += 1 << (w - 6)
        assert crest(m, w) == target
    assert m < 1 << (n - 5) and m != 4
    x = crest(m, n)
    for bit in word:
        assert (x & 1) == (bit == "O")
        x = step(x)
    return word.count("O"), width, m.bit_length()


def audit():
    """Check optimized arithmetic against independent finite definitions."""
    for h, d in power_gaps():
        brute = max([2] + [relative_cost(2**a, 3**b)
                           for a in range(h + 1) for b in range(h + 1) if a or b])
        assert d == brute
        if h == 64:
            break
    states = []
    for r in range(1, 21):
        x = 3**r - 1
        s = carry = 0
        for t in range(25):
            assert (x + 1) << t == 3**(r + s) + carry
            assert 0 <= carry < 3**t
            assert 4 * step(x) + 1 == (3 if x & 1 else 1) * (2 * x + 1)
            states.append((x, t, 3**(r + s), carry))
            if x & 1:
                carry *= 3
                s += 1
            else:
                carry += 1 << t
            x = step(x)
    for k, (x, i, a, c) in enumerate(states):
        for y, j, b, d in states[:k]:
            h = max(i, j)
            z = (c << (h - i)) - (d << (h - j))
            total = (a << (h - i)) - (b << (h - j)) + z
            assert total == (x - y) << h
            if x != y:
                left, right = x, y
                length = 0
                while (left - right) % 2 == 0:
                    left, right = step(left), step(right)
                    length += 1
                assert (total & -total) == 1 << (h + length)
    return len(states) * (len(states) - 1) // 2


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--budget-limit", type=int, default=2048,
                        help="last Mersenne exponent to check for the 55%% criterion")
    args = parser.parse_args()
    if args.budget_limit < 6:
        parser.error("the budget test starts at exponent 6")
    print("Checked pairs:", audit())
    print("Large-state clock limit:", verify_log_gap())
    print("Dense 815-bit example (odds, distinct window width, bits in least M):",
          dense_word_example())
    print("    r     old general   high  match      i      j   odds    cap  first")
    for m in range(2, 9):
        r = 1 + 2 * 3**m
        odds, first = trace(r, 5 * r)
        row = (*windows(r), *longest_match(r), odds, 11 * r // 4, first)
        print(f"{r:5d} " + " ".join(f"{str(v):>6}" for v in row))
    print(f"55% test exceptions for 6..{args.budget_limit} (r, odds, first descent by 5r):")
    failures = budget_scan(args.budget_limit)
    print(failures)
    for r, _, first in failures:
        if first is None:
            print(f"Extended direct check for r={r}, first descent by 10r:", trace(r, 10 * r)[1])
