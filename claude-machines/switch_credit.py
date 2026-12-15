"""A positive-weight open walk from zero for every carry switch k >= 5.

Run with python3 -B claude-machines/switch_credit.py. The proof of the
reduction to finite arithmetic is in paper/switch-credit.md. The check
does not assume that an open walk can return to its starting residue.
"""

from functools import lru_cache
from itertools import product

from switch_gain import run, shortcut


def guarded(Q, x):
    return x % 2 and 3*x + 1 >= 2*Q


def replay(k, controls, x=0):
    """Simulate the real low graph, including every guard and reduction."""
    Q = 1 << k
    bits = []
    for a in controls:
        assert 0 <= x < Q and a in (0, 1)
        assert a or not guarded(Q, x)
        mid = (shortcut(x) + a*(Q//2)) % Q
        bits.extend((x % 2, mid % 2))
        x = shortcut(mid) % Q
    return x, bits


def initial(p):
    """After b=5+p read ticks x+1=c*2^(k-b), where p=k%2.

    Controls are in time order. These formulas follow by halving the
    affine rows in the paper. All eight prefixes are legal.
    """
    for a, u, v in product((0, 1), repeat=3):
        if p:
            c = (3 + 9*a + 12*u - 16*a*u) + 16*v
        else:
            c = (3 + 3*a + 4*u - 8*a*u) + 16*v
        yield c, (a, u, v)


@lru_cache(None)
def coefficients(p, t):
    """Continue the odd run until tick t relative to the end of loading."""
    if t == 5+p:
        return tuple(initial(p))
    H = 1 << (t-1)
    out = []
    for c, word in coefficients(p, t-1):
        # The previous tick is t-1. At odd ticks there is no wire.
        if t % 2 == 0:
            choices = (0,)
        elif 3*c > 2*H:
            choices = (1,)
        else:
            choices = (0, 1)
        for a in choices:
            new = ((3*c + a*H - 1) % (2*H)) + 1
            out.append((new, word + (a,) if t % 2 else word))
    return tuple(out)


@lru_cache(None)
def options(p, j):
    """Each multiplier times d gives x_k+1 modulo 2^m."""
    m = 2*j-p
    t = max(m, 5+p)
    base = 1 << m
    inv = pow(3, 5+p-t, base)
    return tuple((c*inv % base, word) for c, word in coefficients(p, t))


@lru_cache(None)
def parts(n):
    """Precompute the ordinary exit, odd count and slope for n ticks."""
    return [(y, s, 3**s) for y, s in (run(x, n) for x in range(1 << n))]


def find(p, j, d):
    # Two exact table lookups per word. The next j parities after
    # n ticks depend only on the low j bits of the exit.
    n = j-p
    low, high = parts(n), parts(j)
    mask = (1 << n) - 1
    upper = (1 << j) - 1
    for factor, word in options(p, j):
        z = factor*d - 1
        y, s, mul = low[z & mask]
        if s + high[(y + mul*(z >> n)) & upper][1] >= j+4:
            return word
    return None


def cover(p):
    # d=3^(k-5-p) is 3 mod 8. At j=5 use all such classes.
    expected = ((128, 479, 1528, 3572, 4949, 2922, 457, 9, 0),
                (64, 256, 886, 2252, 3417, 2010, 453, 95, 0))
    todo = list(range(3, 1 << (10-p), 8))
    total = 0
    print("width parity", p, "   j   candidates   uncovered")
    for j in range(5, 14):
        modulus = 1 << (2*j-p)
        failures = []
        for d in todo:
            word = find(p, j, d)
            if word is None:
                failures.append(d)
                continue
            # Separately check each winning witness by ordinary iteration.
            t = max(2*j-p, 5+p)
            factor = factors(p, t)[word] * pow(3, 5+p-t, modulus)
            assert run((factor*d-1) % modulus, 2*j-p)[1] >= j+4
            total += 1 << (2*(13-j))
        print(f"{j:20} {len(todo):12} {len(failures):11}", flush=True)
        assert len(failures) == expected[p][j-5]
        todo = [d + u*modulus for d in failures for u in range(4)]
    assert not todo and total == 1 << (26-p-3)


@lru_cache(None)
def factors(p, t):
    return {word: c for c, word in coefficients(p, t)}


# The general proof needs k >= 26-p. Shorter widths are direct witnesses.
SMALL = {
    5: '1010001010101111',
    6: '10100011100000111000001110000011111',
    7: '1011011101101111',
    8: '101110000111111',
    9: '1011111100111111',
    10: '1011110111110111111',
    11: '10111101111111111111',
    12: '10111101111011111111',
    13: '1011111001101101111111',
    14: '10111111000011001111111',
    15: '10111111111010001111111',
    16: '1011111111001000111111111',
    17: '10111111111101111111111',
    18: '10111111111001100111111111',
    19: '1011111111111110110111111111',
    20: '1011111111100001101111111111',
    21: '10111111111110101001111111111',
    22: '101111111111010000111111111111',
    23: '10111111111111011011111111111',
    24: '1011111111111111101111111111111',
}


def program(k):
    """Return a positive open walk. The post-load choices use at most 26 bits of d."""
    if k in SMALL:
        return tuple(map(int, SMALL[k]))
    assert k >= 25
    p = k % 2
    d = pow(3, k-5-p, 1 << (26-p))
    load = tuple(int(i != 1) for i in range(k//2))
    for j in range(5, 14):
        prefix = find(p, j, d)
        if prefix is not None:
            return load + prefix + (1,)*(k//2 + j - len(prefix))
    raise AssertionError(k)


def check(k):
    word = program(k)
    end, bits = replay(k, word)
    weight = sum(bits) - len(word)
    assert weight > 0 and (k == 6 or len(word) <= k+13-k%2)
    if k >= 25:
        p = k % 2
        assert bits[:k-p] == [0]*(k-p)
        assert bits[k-p:2*k-p] == [0]*p + [1, 0, 1, 0, 0] + [1]*(k-5-p)
    return len(word), weight, end


def first_positive_six():
    """Maximal weight by endpoint at each exact length in the 64-state graph."""
    scores = {0: 0}
    for n in range(1, 36):
        best = {}
        for x, score in scores.items():
            for a in (0, 1):
                if a or not guarded(64, x):
                    y, pair = replay(6, (a,), x)
                    candidate = score+sum(pair)-1
                    best[y] = max(best.get(y, candidate), candidate)
        if max(best.values()) > 0:
            return n
        scores = best


def tuned_width(j):
    """Get weight j-7 at k=5+10s by lifting one bit of s at a time."""
    assert j >= 8
    m = 2*j-1
    c = 3
    # The first three controls after loading are zero. Later controls are 1.
    for t in range(6, m):
        H = 1 << t
        c = (3*c + (H if t % 2 == 0 else 0) - 1) % (2*H) + 1
    s = 0
    for i in range(3, m):
        modulus = 1 << (i+1)
        if (c*pow(3, 5+10*s-m, modulus) + 7) % modulus:
            s += 1 << (i-3)
        assert (c*pow(3, 5+10*s-m, modulus) + 7) % modulus == 0
    period = 1 << (m-3)
    while 5+10*s < m:
        s += period
    k = 5+10*s
    assert (c*pow(3, k-m, 1 << m) + 7) % (1 << m) == 0
    if k <= 50000:
        r = k//2
        controls = (1, 0) + (1,)*(r-2) + (0,)*3 + (1,)*(r+j-3)
        _, bits = replay(k, controls)
        assert bits[-m:] == [0]*3 + [1]*(m-3)
        assert sum(bits)-len(controls) == j-7
    return k


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are active')
    for parity in (0, 1):
        cover(parity)
    for width in [*range(5, 257), 511, 512, 1001, 10000]:
        length, gain, y = check(width)
        if width in (5, 6, 25, 26, 45, 1001, 10000):
            print(f'k={width}: {length} pairs, weight +{gain}, end mod 256 = {y % 256}')
    print('Low-graph replays passed.')
    assert first_positive_six() == 35
    for j in (8, 9, 10, 20, 40):
        k = tuned_width(j)
        method = "replay" if k <= 50000 else "modular check"
        print(f"k={k}, weight +{j-7} ({method})")
