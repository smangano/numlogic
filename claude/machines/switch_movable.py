"""Replay fixed-budget placement and different endpoints of identical weight."""

from itertools import product

from switch_credit import guarded, program, replay
from switch_gain import shortcut


def parity(x, t):
    for _ in range(t):
        x = shortcut(x)
    return x % 2


def encode(word, movable):
    """Choose either one wire per slot or exactly one 1 per two slots."""
    digits = []
    x = 0
    for b in word:
        i = len(digits)
        a = b ^ parity(2*x, 2*i+1)
        digits.append(a)
        x += a * 4**i
        if movable:
            digits.append(1-a)
            x += (1-a) * 4**(i+1)
    return digits, 2*x


def check_word(word, movable):
    digits, goal = encode(word, movable)
    r = len(digits)
    k = 2*r + 1
    x, load = replay(k, digits)
    assert x == goal and not any(load)
    if movable:
        assert all(sum(digits[i:i+2]) == 1 for i in range(0, r, 2))
    _, read = replay(k, [1]*r, x)
    assert tuple(read[1::4 if movable else 2]) == word
    return ''.join(map(str, digits)), x, ''.join(map(str, read))


def feedback(k, s, message, n):
    """Repair three pairs then use every fourth control for data."""
    Q = 1 << k
    x = s
    for i in range(n):
        if i % 4 == 3:
            assert not guarded(Q, x)
            a = parity(x, k) ^ message[i//4]
        elif guarded(Q, x):
            a = 1
        else:
            a = int(guarded(Q, replay(k, [0], x)[0]))
        yield a
        x = replay(k, [a], x)[0]


def endpoints(k):
    controls = program(k)
    n = k//2
    s, _ = replay(k, controls[:-n])
    _, expected = replay(k, controls)
    assert sum(expected) > len(controls)
    cells = set()
    for message in product((0, 1), repeat=k//8):
        suffix = tuple(feedback(k, s, message, n))
        y, bits = replay(k, controls[:-n]+suffix)
        assert bits == expected
        assert all(parity(y, 6+k%2+8*i) == b for i, b in enumerate(message))
        cells.add(y)
    assert len(cells) == 1 << (k//8)
    if k in (17, 25, 45, 80):
        print(f'k={k}: {len(cells)} endpoints, {len(controls)} pairs, '
              f'weight +{sum(expected)-len(controls)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are active')
    for m in range(9):
        for word in product((0, 1), repeat=m):
            for fixed in (False, True):
                check_word(word, fixed)
    print('511 words tested in both modes. Example for 1011 at k=17:',
          check_word((1, 0, 1, 1), True))
    for width in [*range(5, 51), 64, 80]:
        endpoints(width)
