"""Generate parity prefixes by widening the switch. No graph search.

Run with --word 001101 to request 1110 followed by 001101.
Run with --width 155 --word 01 to place the same code at a fixed width.
Run with --blocks 3 to request exactly three 1110s then an even tick.
The bit-lifting calculation never needs to store 2**k.
"""

import argparse
from itertools import product

from switch_paths import shortcut
from switch_approach import forward


def width(s):
    return 5 + 20*s


def entry(s, bits):
    """X(s) modulo 2**bits. The requested precision is much less than k."""
    modulus = 1 << bits
    return (1 + 6*pow(59049, s, modulus)) % modulus


def prefix(s, length):
    """Before the switch can affect the requested bits, use ordinary T."""
    assert length <= width(s)
    x = entry(s, length)
    word = []
    for _ in range(length):
        word.append(str(x % 2))
        x = shortcut(x)
    return "".join(word)


def schedule(word):
    """One extra parity bit per iteration. Match SmallMachineProgram.schedule."""
    s = 1
    for m, bit in enumerate(word):
        a, b = s + (1 << m), s + (2 << m)
        s = a if prefix(a, m+5)[-1] == bit else b
    return s


def exact_index(m):
    """Force the first disagreement with the target at bit m+4."""
    s = 1
    for i in range(m):
        t = s + (1 << i)
        g = 5 + 11*pow(59049, t, 1 << (i+5))
        s = t if g >> (i+4) & 1 else t + (2 << i)
    return s


def follow(Q, x, controls):
    word = []
    for a in controls:
        mid = (shortcut(x) + int(a)*(Q//2)) % Q
        word.append(str(x % 2) + str(mid % 2))
        x = next(y for y, bit in forward(Q, x) if bit == int(a))
    return x, "".join(word)


def replay(s, expected):
    """Run the low graph at full width, starting from residue zero."""
    k = width(s)
    r, Q = k//2, 1 << k
    x, _ = follow(Q, 0, "101" + "0"*(r+2))
    assert x == 1
    x, launch = follow(Q, x, "1" + "0"*(r-1))
    assert launch == "10"*r and x == 1 + 6*59049**s < (3*Q-19)//11
    _, bits = follow(Q, x, "1"*((len(expected)+1)//2))
    assert bits.startswith(expected)


def replay_placed(k, s, expected):
    """Three one-bits in the initial r controls, at 0, 2 and h."""
    h, r, Q = 3+10*s, k//2, 1 << k
    assert k % 2 and h < r
    controls = "".join("1" if i in (0, 2, h) else "0" for i in range(r))
    x, initial = follow(Q, 0, controls)
    assert initial == "00"*r and x == 34 + 2*4**h
    x, coast = follow(Q, x, "0"*h)
    assert x == 1 + 6*59049**s and x < Q
    assert coast == "0101001000" + "10"*(h-5)
    assert (initial+coast).count("1") - (r+h) == -r-2
    _, bits = follow(Q, x, "1"*((len(expected)+1)//2))
    assert bits.startswith(expected)


def check(s, expected, k=None):
    assert prefix(s, len(expected)) == expected
    # Bound the cost of literal full-width simulation for command-line requests.
    if (k or width(s)) <= 10000:
        if k is None:
            replay(s, expected)
        else:
            replay_placed(k, s, expected)
        return "full graph replay"
    return "modular prefix check"


def show(word=None, blocks=None, k=None):
    if word is not None:
        s, expected = schedule(word), "1110" + word
    else:
        m = 4*(blocks-1)
        s, expected = exact_index(m), "1110"*blocks+"0"
        bits = m+5
        target = (-19*pow(11, -1, 1 << bits)) % (1 << bits)
        assert entry(s, bits) ^ target == 1 << (bits-1)
    if k is not None:
        if k % 2 != 1 or k < 9 + 20*s:
            raise SystemExit(f"This placement needs an odd width at least {9+20*s}.")
        print(f"Insert at 0, 2 and {3+10*s} among {k//2} controls.")
    print(f"s={s}, k={k or width(s)}, parity={expected}, {check(s, expected, k)}")


def audit():
    for m in range(7):
        indices = set()
        for bits in product("01", repeat=m):
            word = "".join(bits)
            s = schedule(word)
            indices.add(s)
            replay(s, "1110"+word)
            replay_placed(9+20*((2 << m)-1), s, "1110"+word)
        assert indices == set(range(1 << m, 2 << m))
    print("All 127 words through length 6 passed both full graph replays and index coverage.")
    for word in ("00", "01", "10", "11"):
        show(word=word, k=155)
    for n in (1, 2, 3, 4, 32):
        show(blocks=n)
    show(word="001101")
    # Independent replay of the two controls from Claude's 16:30 board entry.
    Q = 1 << 45
    A = (3*Q-19)//11
    for start, end, controls, weight in (
        (0, A, "10110011001010001111001010111001101011111", -27),
        (A, 0, "11011011111101101101011001010101110101101111101", 8),
    ):
        y, parities = follow(Q, start, controls)
        assert y == end and parities.count("1")-len(controls) == weight
    print("Both width-45 paths passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--word")
    group.add_argument("--blocks", type=int)
    args = parser.parse_args()
    if args.word is not None and set(args.word) - set("01"):
        parser.error("--word must be a binary string")
    if args.blocks is not None and args.blocks < 1:
        parser.error("--blocks must be positive")
    if args.word is None and args.blocks is None:
        if args.width is not None:
            parser.error("specify --word or --blocks with --width")
        audit()
    else:
        show(args.word, args.blocks, args.width)
