"""Read the existing 588-control certificate as a chain of padded lifts.

Run with Python 3.10+ (without -O). No search or external packages.
"""
from itertools import groupby
from pathlib import Path
import re
import sys

from free_bit import scan


def trace():
    lean = Path(__file__).resolve().parents[2] / "lean/SmallMachine1494FreeWitness.lean"
    text = lean.read_text()
    bits = int(re.search(r"def choices : Nat :=\s*(0x[\da-f]+)", text)[1], 16)
    end = int(re.search(r"def target : Nat := (\d+)", text)[1])
    # Prefix a single quotient step from 0 to 1. Seed 2 has quotient 1.
    y = [0, 1]
    for _ in range(588):
        bits, b = divmod(bits, 2)
        y.append(scan(b, y[-1]) // 2)
    assert not bits and y[-1] == end // 2
    assert max(y[:-1]).bit_length() < y[-1].bit_length()
    return y


def labels(path):
    word = ""
    for u, v in zip(path, path[1:]):
        choices = [b for b in (0, 1) if scan(b, u) // 2 == v]
        assert len(choices) == 1
        word += str(2 * (u % 2) + choices[0])
    return word


def project(word, last):
    """One bit up, using only adjacent labels and the last vertex's parity."""
    output = []
    for tag, after in zip(word, word[1:] + str(2 * (last % 2))):
        a, b = divmod(int(tag), 2)
        flip = a ^ b
        v = flip ^ (int(after) // 2)
        output.append(str(2 * v + (flip & (a | v))))
    return "".join(output)


def chain(y):
    # Visit from the highest retained bit down to the unprojected trace.
    for k in reversed(range(y[-1].bit_length())):
        start = next(t for t, z in enumerate(y) if z >> k) - 1
        yield [z >> k for z in y[start:]]


def verify(dump):
    # The wait is on the projected side. The right boundary is the last bit of 3.
    assert labels([0, 1, 3]) == "12" and project("12", 1) == "01"
    y = trace()
    parent = None
    parent_word = ""
    waits = []
    factors = ("31", "101", "201")
    for path in chain(y):
        word = labels(path)
        assert path[:2] == [0, 1]
        if parent is not None:
            d = len(path) - len(parent)
            assert d > 0 and [z // 2 for z in path] == [0] * d + parent
            assert project(word, path[-1]) == "0" * d + parent_word
            waits.append(d)
        else:
            assert path == [0, 1]
        if dump or len(waits) < 4:
            print(f"{len(waits):3} lifts, end {path[-1]}, tags {word}")
        if len(path) < len(y):
            assert all(w not in word for w in factors)
        parent, parent_word = path, word
    assert parent == y and len(waits) == 114 and sum(waits) == 588
    assert len(set(y)) == len(y) == 590
    print("All 590 high rows are distinct on the final path.")
    assert word[5:7] == "31"
    count = next(i for i, d in enumerate(waits) if d != (4, 4, 10)[i % 3])
    assert count == 71
    print(f"{len(waits)} lifts. First {count} waits follow 4,4,10. Next wait {waits[count]}.")
    rest = waits[3 * (count // 3):]
    print("After the complete triples, (delay, repetitions):",
          [(k, len(list(g))) for k, g in groupby(rest)])
    # Chronological growth of the last 23 complete periods, verified separately.
    moves = "".join({1: "G", -2: "S"}[v.bit_length() - u.bit_length()]
                    for u, v in zip(y[-415:-1], y[-414:]))
    assert moves == "SGGSGGSGGGSGGGSGGG" * 23
    assert all((scan(b, u) // 2).bit_length() == v.bit_length()
               for u, v in zip(y[-415:-1], y[-414:]) for b in (0, 1))
    assert all(y[t] >> 3 != y[t-18] for t in range(len(y)-396, len(y)))
    print("23 full Q periods, no exact three-bit translation in 396 comparisons.")
    print("At each of the 414 recorded rows, both controls give the same next width.")
    print("Last word begins", word[:12], "and fails at 31 (positions 6 and 7).")


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ["--all"]):
        raise SystemExit("Usage: python3 -B replay_lifts.py [--all]")
    verify("--all" in sys.argv)
