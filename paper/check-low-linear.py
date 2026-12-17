"""Finite checks for low-linear-wait.md, sections 6.1 and 4. Python 3.8+.

These check the arithmetic and the counting with all canonical high words.
No particular comparator, asymptotic estimate or density theorem is assumed.
"""
from collections import Counter, defaultdict
from itertools import combinations


def minus(x, ticks, odds=0):
    """Run the actual 3x-1 rule, counting odd inputs."""
    for _ in range(ticks):
        if x & 1:
            odds += 1
            x = 3*x - 1
        x //= 2
    return x, odds


def next_block(left, right):
    """Return common bits (low first) as an integer and their length."""
    (m, s), (n, t) = sorted((left, right), key=lambda z: (z[1], z[0]))
    if s < t:
        f = n - 1 - 3**(t-s)*(m-1)
        # Force the smaller-count side even if F=0, odd otherwise.
        return (m & 1) ^ int(f != 0), 1
    gap = n - m
    assert gap > 0
    if not gap & 1:
        return m & 1, 1
    z = 3*gap + 1
    p = (z & -z).bit_length() - 1
    modulus = 1 << (p+1)
    b = (1-3*m)*pow(3**(s+1), -1, modulus) % modulus
    x = m + 3**s*b
    assert (3*x-1) % modulus == 0 and 3*(x+gap) % modulus == 1 << p
    small, large = minus(x, p+1), minus(x+gap, p+1)
    assert small[1] == large[1] == 1
    assert large[0]-small[0] == (z-(1 << p)) // modulus < gap
    return b, p+1


def merge(prefixes, a):
    """Keep merges while extending every prefix by exactly the same bits."""
    states = [minus(x, a) for x in prefixes]
    length, extension = a, 0
    for j in range(1, len(states)):
        while states[0] != states[j]:
            b, size = next_block(states[0], states[j])
            extension += b << length
            length += size
            states = [minus(m + 3**s*b, size, s) for m, s in states]
    m, s = states[0]
    assert extension < 1 << length
    # Independent replay from the original seeds, also with two higher tails.
    for tail in (0, 1, 11):
        for x in prefixes:
            assert minus(x + extension + (tail << length), length) == (m + 3**s*tail, s)
    return length, m, s


def test_mergers():
    assert merge([26, 27], 5) == (5, 7, 2)
    lengths = [merge(pair, a)[0] for a in range(1, 7)
               for pair in combinations(range(1 << a), 2)]
    print(f"Pairs through six bits: {len(lengths)}, longest merged length {max(lengths)}")
    for a in (2, 3):
        length, _, s = merge(range(1 << a), a)
        print(f"All {1 << a} prefixes: {length} ticks, {s} odd")


def has_marker(n):
    """P = 111 (u = 1, q = 1). Leading zero padding cannot create it."""
    return bool(n & (n >> 1) & (n >> 2))


def count_high(v, ell):
    """Use L = ell. Test bins from tick 12 and common markers from tick 40."""
    c, h = 3, 3  # S: 3 -> 4 -> 2 -> 1
    end, odd = minus(c, h)
    assert end == 1
    d = h - odd
    m = v + ell
    stop = (3**v).bit_length() - 1 - 2*ell
    assert 40 <= v < stop
    powers = [3**i for i in range(stop+1)]
    bins = defaultdict(Counter)
    all_times = post = post_bins = 0
    for high in range((1 << (ell-1)) + 1, (1 << ell) + 1):
        y = (high << v) - c
        assert y.bit_length() == m
        p = error = 0
        last_miss = last_bin_miss = -1
        for t in range(stop+1):
            k = max(0, t-v)
            if t >= 12:
                # A = num / 2^k. Use integer arithmetic even at bin boundaries.
                num = powers[min(v, t)-d+p] << max(0, v-t)
                assert (y << k) == high*num - powers[p] + error
                assert 0 <= error <= powers[k] - (1 << k)
                assert error + (1 << k) <= powers[p] << (k-p)
                f = num.bit_length() - 1 - k + ell + 2
                b = min(ell, f-m)
                g = f-b
                assert b >= 5 and g >= m and (k == 0 or b == ell)
                assert abs((y << k) - high*num) <= powers[k] <= 1 << (k+g)
                assert 1 << (f-3+k) < high*num < 1 << (f-1+k)
                assert y < 1 << f
                bins[t, p, b][y >> g] += 1
                if not has_marker(y >> g):
                    last_bin_miss = t
                if not has_marker(y >> m):
                    last_miss = t
            if t >= v and y & 1:
                p += 1
                error = 3*error + (1 << k)
            y = (3*y+1)//2 if y & 1 else y//2
        if (v, ell, high) == (96, 9, 332):
            assert last_miss < 40
        all_times += last_miss < 40
        post += last_miss <= v
        post_bins += last_bin_miss <= v
    for (_, _, b), group in bins.items():
        assert max(group.values()) <= 13 << (ell-b)
        # A missing marker must be absent at every disjoint three-bit slot.
        missing = sum(not has_marker(word) for word in group)
        assert missing <= 7**(b//3) << (b % 3)
    assert post_bins <= post and 0 < all_times <= post
    if (v, ell) == (96, 9):
        assert (all_times, post_bins, stop) == (2, 0, 134)
    print(f"{v:3} {ell:2} {stop:3} {1 << (ell-1):5} {len(bins):6} "
          f"{post_bins:9} {post:9} {all_times:9}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    test_mergers()
    print("P = 111, c = 3. Groups count occupied (time, odd count) pairs.")
    print("Last three columns count H with P at every indicated tick through R.")
    print("  V  L   R     H groups   bins>V exposed>V exposed>=40")
    for v in (64, 96, 128):
        for ell in range(9, 13):
            count_high(v, ell)
