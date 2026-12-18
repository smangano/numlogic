"""Produce the parameters of the local single-one examples.

python3 -B claude/machines/switch_single.py
python3 -B claude/machines/switch_single.py 8 8

The parameter search uses modular arithmetic even for enormous widths.
With no arguments we additionally simulate all local branches for three
examples. See notes/switch-single.md for the unbounded argument.
"""
import sys
from itertools import product
from typing import NamedTuple


class Example(NamedTuple):
    d: int
    e: int
    J: int
    s: int
    H: int
    B: int
    k: int


def construct(d, e):
    """The smallest chosen J, then B >= 3 by lifting powers of four."""
    if d < 1 or e < 0:
        raise ValueError("require d >= 1 and e >= 0")
    D = d+1
    mod = 4**(e+2)
    J = max(e, 1)
    while True:
        s = 3*((-20*pow(3, -D-2, mod)-5*pow(3, J, mod)) % mod)
        H = 2 + 4**(D-1)*s
        if 4*H < 3**(D+J):
            break
        J += 1
    K = D+J+2
    m = 3**K
    target = ((2 + 15*3**J*pow(4, -J-1, m))*pow(H, -1, m)) % m
    B = 0
    for n in range(1, K):
        step = 3**(n-1)
        B = next(b for b in (B, B+step, B+2*step)
                 if (pow(4, b, 3**(n+1))-target) % 3**(n+1) == 0)
    if B < 3:
        B += 3**(K-1)
    assert s > 0 and s % 3 == 0
    assert (pow(4, J+1, m)*(pow(4, B, m)*H-2)-15*3**J) % m == 0
    v = 2 + 3**D*(s+5*3**(J+1))//4
    assert (s+5*3**(J+1)) % 4 == 0
    assert (3*v-1) % 4**(e+1) == 0
    return Example(d, e, J, s, H, B, 2*(D+1+J+B))


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def advance(x, n):
    for _ in range(n):
        x = T(x)
    return x


def parity(x, n):
    word = []
    for _ in range(n):
        word.append(x % 2)
        x = T(x)
    return word, x


def replay(example):
    """Check the orbit, known delay bits, and every legal local word."""
    d, e, J, s, H, B, k = example
    D = d+1
    Q = 1 << k
    N = 2+4**J*((4**B*H-2)//3**J)
    Y0 = (4*N-5)//9
    assert 9*Y0+5 == 4*N and (Y0-2) % 3**D == 0
    t = (Y0-2)//3**D
    x = 2+4**D*t
    assert 0 < x < Q
    assert parity(x, k) == ([0, 1]*D+[1, 1]+[0, 1]*J+[0, 0]*B, H)
    # The first ordinary pair precedes the tested suffix. Its delayed
    # middle is the fixed feeder of the first possible pulse.
    start = T(T(x))
    before, _ = parity(start, k)
    assert before[-1] == 1 and sum(before[::2]) == 1
    length = d+1+e
    expected = [0, 1]*d+[1, 1]+[0, 1]*e
    assert before[:2*length] == expected
    distinguished = (0,)*(d-1)+(1, 1)+(0,)*e
    total = 0
    found = False
    for word in product((0, 1), repeat=length):
        y = start
        for a in word:
            if not a and y % 2 and 3*y+1 >= 2*Q:
                break
            mid = (T(y)+a*(Q//2)) % Q
            y = T(mid) % Q
        else:
            total += 1
            # Now read from the endpoint up to the last delayed bit.
            delayed, _ = parity(advance(y, k-2*length), 2*length)
            if word == distinguished:
                assert delayed == expected
                found = True
            b = delayed[::2]
            index = b.index(1)
            assert index <= d and (before[-1] if index == 0 else delayed[2*index-1])
    assert found and total
    print(f"All {total} legal local words passed.")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (1, 3):
        raise SystemExit("Use python3 -B claude/machines/switch_single.py [d e]")
    if len(sys.argv) == 3:
        print(construct(int(sys.argv[1]), int(sys.argv[2])))
    else:
        for args in ((1, 0), (1, 1), (3, 0)):
            result = construct(*args)
            print(result)
            replay(result)
