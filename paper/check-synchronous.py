"""Finite checks for the synchronous ranking paper. Run with Python 3.

Compare each one-step NFA with the exact shortcut graph on *all* padded
column strings through MAX_COLS, including malformed strings. This checks
the constructions used in the written bound, not the bound at every r.
"""
from itertools import product, zip_longest

MAX_COLS = 12
PAD = None
BLANK = (PAD, PAD)
COLUMNS = tuple(product((0, 1, PAD), repeat=2))
START = ()


def tick(x):
    return (3*x + 1)//2 if x % 2 else x//2


def low(state, x, y):
    """1 + 2*6*3*3 states. Each track remembers 0, 1, or finished."""
    if state == START:
        if PAD in (x, y):
            return
        choices = [(b, b) for b in (0, 1)]
    else:
        b, d, last_x, last_y = state
        for old, new in ((last_x, x), (last_y, y)):
            if (old is PAD and new is not PAD) or (old == 0 and new is PAD):
                return
        choices = [(b, d)]
    for b, d in choices:
        v = d + (1+2*b)*(x or 0) - 2*(y or 0)
        if v % 2 == 0:
            assert -2 <= v//2 <= 3
            yield b, v//2, x, y


def low_final(state):
    return state != START and state[1] == 0 and 0 not in state[2:]


def high(state, x, y):
    """1 + 2*3*13*2 states. Guess b and delta = width(y) - width(x)."""
    if state == START:
        if (x, y) != (1, 1):
            return
        choices = product((0, 1), (-1, 0, 1), (0,))
    else:
        b, delta, d, finished = state
        if finished or (x, y) == BLANK:
            if (x, y) == BLANK and (finished or delta == 0):
                yield b, delta, d, True
            return
        choices = [(b, delta, d)]
    for b, delta, d in choices:
        end = PAD in (x, y)
        if end and delta != (1 if x is PAD else -1):
            continue
        v = (2*d + 2 * 2**max(delta, 0) * (y or 0)
             - (1+2*b) * 2**max(-delta, 0) * (x or 0))
        if abs(v) <= 6:
            yield b, delta, v, end


def high_final(state):
    if state == START:
        return False
    b, delta, d, finished = state
    return (finished or delta == 0) and d == b * 2**abs(delta)


def check_graph(step, final, high_first):
    # Search all NFA paths. A prefix with no surviving path has no
    # accepted extensions, so entire subtrees can be skipped.
    accepted = set()

    def visit(state, word):
        if final(state):
            accepted.add(word)
        if len(word) < MAX_COLS:
            for pair in COLUMNS:
                for nxt in step(state, *pair):
                    visit(nxt, word + (pair,))

    visit(START, ())

    def digits(x):
        bits = tuple(map(int, bin(x)[2:]))
        return bits if high_first else bits[::-1]

    expected = set()
    for x in range(1, 2**MAX_COLS):
        word = tuple(zip_longest(digits(x), digits(tick(x)), fillvalue=PAD))
        for extra in range(MAX_COLS - len(word) + 1):
            expected.add(word + (BLANK,)*extra)
    assert accepted == expected, (step.__name__, next(iter(accepted ^ expected)))
    print(f"{step.__name__}: {len(accepted)} accepted strings through {MAX_COLS} columns")


def alternative(x):
    if x % 2 == 0:
        return x//2
    x //= 2
    carry, value, place = 2, 0, 1
    while x or carry:
        bit = x % 2
        value += place * ((carry + bit) % 2)
        carry = 2 if bit else max(0, carry-1)
        x //= 2
        place *= 2
    return value


def key(x):
    ones = [i for i in range(x.bit_length()) if (x >> i) & 1]
    parity = ones[-1] % 2
    opposite = [i for i in ones if i % 2 != parity]
    if opposite:
        return 1, next(i for i in ones if i > opposite[-1]), 0, 0
    packed = [i//2 for i in ones]
    index = packed[1] if packed[0] == 0 and len(packed) > 1 else 0
    return 0, packed[-1]+1, index, parity


def orbit(step, x, ticks):
    path = [x]
    for _ in range(ticks):
        path.append(step(path[-1]))
    return path


def minus(x):
    return (3*x-1)//2 if x % 2 else x//2


def check_minus():
    # The six zeros must face padding on the seed, followed by a leading 1.
    x = 2**12 + 1
    y = orbit(minus, x, 12)[-1]
    assert y == 3**12 + 1 == 531442
    assert f"{x:->20b}" == "-------1000000000001"
    assert f"{y:b}" == "1" + "000000" + "1101111110010"
    # Independent checks of the affine identity and the return bound.
    for x in range(1, 4097):
        y, mult, error = x, 1, 0
        for t in range(1, 21):
            if y % 2:
                mult *= 3
                error = 3*error + 2**(t-1)
            y = minus(y)
            assert 2**t*y == mult*x - error
            assert 0 <= error <= 3**t - 2**t
            if y == x:
                assert x + 2**t <= 3**t
    print("3x-1: aligned example and 4096 positive seeds through 20 ticks")


def examples():
    path = orbit(tick, 4095, 101)
    assert path[:6] == [4095, 6143, 9215, 13823, 20735, 31103]
    assert path.index(1) == 101 and 129407 not in path
    assert 2**15 - path[5] == 2**17 - 129407 == 1665
    other = orbit(tick, 129407, 60)
    assert other[5] == 982691 and other.index(1) == 60
    assert bin(other[5]).startswith("0b111")
    # Section 9b. Delete the second and third bits from the right.
    x, y = 63, tick(63)
    assert y == 95
    assert [2*(y >> k) - 3*(x >> k) for k in (1, 3)] == [1, 1]
    short_x, short_y = ((n >> 3)*2 + n % 2 for n in (x, y))
    assert (short_x, short_y) == (15, 23) and tick(short_x) == short_y
    assert [3 + (c*2)**3 - 1 for c in (160, 6)] == [32768002, 1730]
    u = orbit(alternative, 7, 10)
    assert u == [7, 11, 17, 42, 21, 32, 16, 8, 4, 2, 1]
    assert all(key(x) > key(y) for x, y in zip(u, u[1:]))
    print("U:", [(x, key(x)) for x in u])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    check_graph(low, low_final, False)
    check_graph(high, high_final, True)
    check_minus()
    examples()
    print("All checks passed.")
