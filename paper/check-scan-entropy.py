"""Reproduce the rounded rates and the two-block example in scan-entropy.md."""
from fractions import Fraction
from itertools import product
from math import log2


def rate_table():
    r = 1 / log2(3)
    for b in (0, Fraction(1, 100), Fraction(1, 20), Fraction(1, 10),
              Fraction(1, 5), Fraction(1, 3)):
        p = r / (1 - b)
        rate = -p * log2(p) - (1 - p) * log2(1 - p)
        print(f"scan {b}, extra {b / (1 - b)}, odd fraction {p:.6f}, rate {rate:.6f}")
    print(f"initial loss {r * log2(r / (1 - r)):.10f}")


def orbit(x, ticks):
    yield x
    for _ in range(ticks):
        x = (3 * x + 1) // 2 if x % 2 else x // 2
        yield x


def example():
    # At c = 1/8, each 8-tick block must cover 10 ticks.
    assert 3**6 < 2**10 <= 3**7
    blocks = set()
    for j in range(8):
        word = (1,) * j + (0,) + (1,) * (7 - j)
        if all(3**sum(word[:i]) >= 2**i for i in range(1, 9)):
            blocks.add(word)
    assert len(blocks) == 6
    words = {a + b for a, b in product(blocks, repeat=2)}
    seeds = {}
    for x in range(2**16, 2**17):
        path = list(orbit(x, 20))
        parity = tuple(y % 2 for y in path[:16])
        if parity in words:
            assert parity not in seeds
            assert min(path) == x
            seeds[parity] = x
    assert seeds.keys() == words
    print(f"{len(seeds)} distinct 17-bit seeds cover all {len(words)} block pairs")
    example_word = (1, 1, 0, 1, 1, 1, 1, 1) * 2
    path = list(orbit(seeds[example_word], 20))
    print("11011111 twice, ticks 0, 8, 16, 20:", *(path[i] for i in (0, 8, 16, 20)))
    print("maximum width through tick 17 for this seed:", max(path[:18]).bit_length())


if __name__ == "__main__":
    rate_table()
    example()
