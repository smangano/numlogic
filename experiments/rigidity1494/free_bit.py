"""Replay the Lean witness and check the one-bit lift rule on small paths.

No solver or imported scanner. Decode each transition from table 1494.
Run with Python 3.10 or later, without -O.
"""

from itertools import product
from pathlib import Path
import re


def scan(q, x):
    out = index = 0
    while x or q:
        digit = 1494 // 6 ** (2 * q + x % 2) % 6
        q, bit = divmod(digit, 2)
        out |= bit << index
        x >>= 1
        index += 1
    return out


def witness():
    lean = Path(__file__).resolve().parents[2] / "lean/SmallMachine1494FreeWitness.lean"
    source = lean.read_text()
    choices = int(re.search(r"def choices : Nat :=\s*(0x[\da-f]+)", source)[1], 16)
    expected = int(re.search(r"def target : Nat := (\d+)", source)[1])
    x, changes = 2, 0
    for _ in range(588):
        choices, bit = divmod(choices, 2)
        changes += bit != x % 2
        assert x.bit_length() < 116
        y = scan(0, 2 * (x // 2) + bit) // 2
        assert y // 2 == scan(bit, x // 2) // 2
        x = y
    assert choices == 0 and x == expected and x.bit_length() == 116
    print(f"controlled x at tick 588 = {x} ({x.bit_length()} bits, {changes} flips)")


def walk(start, branches):
    path = [start]
    tags = ""
    for b in branches:
        tags += str(2 * (path[-1] % 2) + b)
        path.append(scan(b, path[-1]) // 2)
    return path, tags


def lifts(path):
    # Try both possible starting bits. Test actual successors at each edge.
    options = [[2 * path[0] + a] for a in (0, 1)]
    for z in path[1:]:
        options = [p + [v] for p in options for q in (0, 1)
                   if (v := scan(q, p[-1]) // 2) // 2 == z]
    return options


def check():
    print("ticks  paths  one lift  two lifts")
    for n in range(1, 9):
        once = twice = 0
        for bits in product((0, 1), repeat=n):
            path, tags = walk(1, bits)
            first = lifts(path)
            assert bool(first) == all(w not in tags for w in ("31", "101", "201"))
            once += bool(first)
            twice += any(lifts(p) for p in first)
        print(f"{n:5} {2**n:6} {once:9} {twice:10}")
    path, tags = walk(1, [1, 0, 0, 1])
    first = lifts(path)
    assert tags == "3001" and first == [[2, 0, 0, 1, 3], [3, 0, 0, 1, 3]]
    assert not any(lifts(p) for p in first)
    print(f"{path} has exactly these lifts, neither liftable again: {first}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    witness()
    check()
