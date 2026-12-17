"""A full finite instance of the low-aligned waiting construction.

Run with python3 -B paper/check-guarded-reader.py. Only integer arithmetic
is used. No list of the exponentially many possible high words is needed.
"""
from fractions import Fraction

GUARD = "01"  # units first
Q = 2
PATTERN = GUARD + "1"*Q + GUARD
TARGET = PATTERN[::-1]  # Python writes the high end first


def step(state, x, y):
    """Blank is zero. The last unequal column determines the state."""
    return state if x == y else x


def scan(x, y):
    # All columns higher than the last difference preserve its decision.
    # The step at that difference ignores the incoming state.
    top = (x ^ y).bit_length() - 1
    if top < 0:
        return 0
    return step(0, (x >> top) & 1, (y >> top) & 1)


def link(word):
    """Relation between states with arbitrary equal-length reply bits."""
    pairs = {(0, 0), (1, 1)}
    for a in word:
        pairs = {(start, step(s, int(a), b)) for start, s in pairs for b in (0, 1)}
    return pairs


def test_reader():
    for x in range(1, 128):
        for y in range(1, 128):
            s = 0
            for j in range(max(x, y).bit_length()):
                s = step(s, (x >> j) & 1, (y >> j) & 1)
            assert s == scan(x, y) == int(y < x)
    assert link(GUARD) == {(0, 0), (0, 1), (1, 0), (1, 1)}
    assert TARGET == "101110"


def count_budget(v, ell, start, stop):
    """Upper bound on the fraction lost among 2^(ell-2) high choices.

    The paper gives 13*2^(ell-b) choices per b-bit bin. Restricting to
    mixed middles leaves 2^(ell-2)-2 choices. Test disjoint six-bit
    slots. Before V,
    b >= min(ell, floor(t/2)) follows from 3^2 > 2^3 and d_0 = 1.
    After V there are k+1 possible odd counts at time V+k.
    """
    s = len(PATTERN)
    miss = Fraction((1 << s) - 1, 1 << s)
    early_slots = min(ell, start // 2) // s
    late_slots = ell // s
    k = stop - v
    assert 0 < k < v
    # At the latest tick with zero further odds, f-m is smallest.
    assert (3**(v-1)).bit_length() - 1 - k - v + 2 >= ell
    pairs = k*(k+3)//2
    relative = Fraction(13 << ell, (1 << (ell-2))-2)
    bound = relative*((v-start+1)*miss**early_slots + pairs*miss**late_slots)
    return early_slots, late_slots, pairs, bound


def witness(v, L, start, certify_budget):
    # W = N-L+t0 with N=V in both finite examples. Each t0 is fixed
    # for the corresponding test. Do not grow t0 in the asymptotic proof.
    assert start == L-2
    W = v-2
    assert W == v-L+start
    ell = L+2
    m = v+ell
    stop = (3**v).bit_length()-1-2*L
    assert stop > m and stop < 2*v
    # The shortest word containing the two guards and >=W middle ones
    # is unique and canonical. This is the numerical minimum.
    minimal = GUARD + "1"*W + GUARD
    assert int(minimal[::-1], 2) == (3 << v)-2
    # d=01 has value 2, so c=2, S(c)=1 and d_0=1.
    c = (1 << len(GUARD)) - int(GUARD[::-1], 2)
    assert c == 2 and c//2 == 1
    # All 0 v' 1 with L arbitrary intervening bits are compatible.
    # Use even the narrower family in which v' has the most common
    # type. A mixed word has full Link, as do 2^L-2 of the L-bit words.
    middle = "1" + "0"*(L-1)
    assert link(middle) == link(GUARD)
    assert (1 << L)-2 >= 1 << (ell-3)
    high_word = "0" + middle + "1"
    assert link(high_word) == link(GUARD)
    H = int(high_word[::-1], 2)+1
    assert H == (1 << (ell-1))+3
    x = (H << v)-c
    assert bin(x)[2:][::-1] == GUARD + "1"*W + high_word
    assert x.bit_length() == m
    print(f"V={v}, W={W}, L={L}, t0={start}, R={stop}, H=2^{ell-1}+3")

    if certify_budget:
        assert v == 1 << 17 and L == 1024*17
        # 1024 > 3/log2(1/rho), with rho = (63/64)^(1/6).
        assert 63**1024 * 2**18 < 64**1024
        a, b, pairs, lost = count_budget(v, ell, start, stop)
        assert lost < Fraction(1, 1000)
        print(f"slots >= {a} early and {b} late, {pairs} late (k,p) pairs")
        print("excluded fraction < 1/1000 by exact rational comparison")

    cutoff = (1 << 256)-1
    assert cutoff.bit_length()+start <= m
    # After the first tick and second tick the seed is smaller. The
    # second one is the last early drop and is our shifted starting point.
    z = (3*H << (v-2))-1
    y, power, odds = x, 1, 0
    drops = []
    last_miss = -1
    post_bins = 0
    for t in range(stop+1):
        assert y > cutoff
        if scan(x, y):
            drops.append(t)
        if t == 2:
            assert y == z
        if t > 2:
            assert not scan(z, y)
        if t <= v:
            assert odds == max(t-1, 0)
        # A = 3^odds * 2^(V-t), also for t>V, where V-t is negative.
        f = power.bit_length()-1+v-t+ell+2
        b = min(ell, f-m)
        g = f-b
        if t >= start:
            assert g >= m and y.bit_length() <= f
            if t <= v:
                assert b >= min(ell, t//2)
            else:
                assert b == ell
                post_bins += 1
            assert b >= len(PATTERN)
        # Inspect only the specified b-bit bin. The first bit of
        # TARGET is 1, so omitted leading zeros cannot affect this test.
        if b < len(PATTERN) or TARGET not in bin(y >> g)[2:]:
            last_miss = t
            assert t < start, (t, b, g)
        if t == stop:
            break
        if y & 1:
            odds += 1
            power *= 3
            y = 3*y+1
        y >>= 1

    assert drops == [1, 2] and post_bins == stop-v
    assert z.bit_length() == m-1
    print(f"last missing bin at tick {last_miss}, "
          f"{stop-start+1} protected ticks including {post_bins} after V")
    print(f"drops below x at {drops}, shifted width {z.bit_length()}, "
          f"no drop below z through {stop-2} ticks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active.")
    test_reader()
    witness(4096, 768, 766, False)
    witness(131072, 17408, 17406, True)
