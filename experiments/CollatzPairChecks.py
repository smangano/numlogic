"""Exact integer checks for aligned Collatz pairs. Run with Python 3.9+."""

from bisect import bisect_left, bisect_right
from itertools import product
from math import comb


def representatives(n, start=0, end=0, a=1, b=1):
    """Normalized start/end for each word. The free displacement is (a,b)."""
    if n == 0:
        yield start, end
        return
    for bit in (0, 1):
        digit = (-end - bit) % 8  # b = 9^depth = 1 mod 8
        end8 = 9 * (end + b * digit) + bit
        assert end8 % 8 == 0
        yield from representatives(n - 1, start + a * digit, end8 // 8, 8 * a, 9 * b)


def minimum_split(left, right):
    """At the cut, match z + 9^left k to a future start mod 8^right."""
    assert left >= 1 and right >= 1
    modulus = 8**right
    scale = 8**left
    inv = pow(9**left, -1, modulus)
    future = sorted(s * inv % modulus for s, _ in representatives(right))
    assert future[0] == 0 and len(future) == 2**right
    assert all(future[i] > future[i - 1] for i in range(1, len(future)))
    best = scale * modulus
    for x, z in representatives(left):
        target = z * inv % modulus
        # Skip the zero seed when the left word is all zero.
        j = (bisect_left if x else bisect_right)(future, target)
        k = (future[j % len(future)] - target) % modulus
        best = min(best, x + scale * k)
    return best


def minimum_sums(n):
    """Independent split by even/odd *positions* using the closed seed formula."""
    modulus = 8**n
    weights = [-(8**i) * pow(9, -i-1, modulus) % modulus for i in range(n)]

    def sums(ws):
        values = [0]
        for w in ws:
            values += [(x + w) % modulus for x in values]
        return values

    even = sorted(sums(weights[::2]))
    best = modulus
    for u in sums(weights[1::2]):
        # Strict cyclic successor excludes the all-zero word.
        j = bisect_right(even, -u % modulus)
        value = (u + even[j % len(even)]) % modulus
        assert value > 0
        best = min(best, value)
    return best


def check_path(w, length):
    """Check the genuine odd-to-odd exponents by ordinary integer division."""
    x = 2 * w - 5
    word = []
    for _ in range(length):
        d = -w % 8
        assert d in (0, 1)
        word.append(d)
        for gap in (1 + d, 2 - d):
            x = 3 * x + 1
            assert x % (2**(gap + 1)) == 2**gap
            x //= 2**gap
        w = (9 * w + d) // 8
        assert x == 2 * w - 5
    return word, w


def check_triangle(bits, states):
    """Compute every subword carry independently from both directions."""
    size = len(bits)
    left = [0] * (size + 1)
    for k in range(size):
        row = []
        for i in range(size - k):
            delta = sum((-1)**(k-j) * comb(k, j) * bits[i+j] for j in range(k+1))
            f = (left[i] + delta + 7) // 8
            b = (left[i+1] + delta + 8) // 9
            assert f == b
            a8 = 8 * f - left[i] - delta
            a9 = 9 * f - left[i+1] - delta
            assert a8 == states[i] // 8**k % 8
            assert a9 == states[i+k+1] // 9**k % 9
            assert (a8 == a9) == (left[i+1] == left[i] + f)
            row.append(f)
        left = row


def small_tests():
    for n in range(2, 12):
        direct = []
        for bits in product(range(2), repeat=n):
            c = sum(bit * 8**i * 9**(n-1-i) for i, bit in enumerate(bits))
            w = -c * pow(9, -n, 8**n) % 8**n
            states = [w]
            for d in bits:
                assert (9 * states[-1] + d) % 8 == 0
                states.append((9 * states[-1] + d) // 8)
            check_triangle(bits, states)
            direct.append((w, states[-1]))
        assert sorted(direct) == sorted(representatives(n))
        least = min(x for x, _ in direct if x)
        assert minimum_sums(n) == least
        for m in range(1, n):
            assert minimum_split(m, n-m) == least
    print("Carries, digits and all splits agree through length 11.")


COMPARISONS = [
    ([0, 0, 5, 12, 32, 33, 38], [11, 16, 23, 25, 28, 34, 35]),
    ([14, 15, 15, 21, 22, 34, 35], [0, 2, 23, 28, 28, 31, 33]),
    ([15, 18, 18, 26, 27, 31, 33], [0, 10, 14, 14, 19, 32, 38]),
]


def certificate():
    """Expand each signed sum directly into its seed and bit coefficients."""
    s = 8**39

    def expand(p):
        a = sum(c * 9**j * 8**(39-j) for j, c in enumerate(p))
        errors = [sum(p[j] * 9**(j-i-1) * 8**(39+i-j)
                      for j in range(i+1, len(p))) for i in range(len(p))]
        return a, sum(min(0, b) for b in errors), sum(max(0, b) for b in errors)

    rows = [[a.count(i) - b.count(i) for i in range(39)] for a, b in COMPARISONS]
    height = 6718419856558
    assert 3 * 9**242 >= height * 8**242
    for p in rows:
        a, low, _ = expand(p)
        assert sum(max(0, c) for c in p) == 7 and a > 0 and a*height + low > 0
    a, _, upper = expand([3*x + 2*y + 3*z for x, y, z in zip(*rows)])
    bound = (8*s - upper + a - 1) // a
    assert bound == 752178107438
    print(f"Three comparisons at 281 pairs give w >= {bound}, x >= {2*bound-5}.")


def main():
    small_tests()
    certificate()
    for n, expected in [(21, 4281226692487), (30, 1760623723517259719),
                        (40, 1117236710262520746304448)]:
        w = minimum_split(n // 2, n - n // 2)
        assert w == minimum_sums(n) == expected
        word, end = check_path(w, n)
        print(f"{n} pairs: least w = {w}, least odd x = {2*w-5}, "
              f"bits = {''.join(map(str, word))}, final w = {end}")
        if n == 40:
            assert end % 8 not in (0, 7)


if __name__ == "__main__":
    main()
