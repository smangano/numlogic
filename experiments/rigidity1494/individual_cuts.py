"""Replay two individual 1494 cut graphs from the Lean witness tables.

Python 3.10+, no solver. Check both sides of the coloring bounds by
arithmetic on the 64 possible low endings, without the minimized DFA.
The universal lower bound and the stage claims are checked in Lean.
"""

from itertools import combinations
from pathlib import Path
import re

from free_bit import scan
from symbolic_cuts import raw_filter

LEAN = Path(__file__).resolve().parents[2] / "lean"


def source(module):
    return (LEAN / f"SmallMachine1494Symbolic{module}.lean").read_text()


def check(word, endpoint, module, clique, run):
    digits = source(module).split(f"def colors{endpoint} :")[1].split(":=")[1]
    colors = re.search(r"\[([0-5,]+)\]", digits)[1].replace(",", "")
    assert len(colors) == len(word) + 1 == 44
    x = 0
    for t in map(int, word):
        assert x < 4096 and t // 2 == x % 2
        x = scan(t % 2, x) // 2
    assert x == endpoint and run(word)[-1]

    def passes(i, j):
        return bool(run(word[:i] + word[j:])[-1])

    assert len(set(colors)) == len(set(clique))
    assert all(0 <= i <= len(word) for i in clique)
    assert all(not passes(i, j) or not passes(j, i) for i, j in combinations(clique, 2))
    count = 0
    for i, a in enumerate(colors):
        for j, b in enumerate(colors):
            if a == b:
                assert passes(i, j)
                count += 1
    print(f"{x}: {len(set(colors))} colors, {count} ordered same-color crossings checked")
    return colors


def main():
    data = source("Ceiling").split("private def anchor :")[1].split("private def caps :")[0]
    words = [v.replace(",", "") for v in re.findall(r"\[([0-3,]+)\]", data)]
    assert len(words) == 11
    a, b = words[0], words[7]
    assert a[:32] == b[:32] and a[32] != b[32]
    run = raw_filter(6)
    check(a, 7464, "Contrast", [42, 29, 3, 30, 37, 31], run)
    c = check(b, 7471, "PathWitness", [33, 0, 12, 9, 36], run)

    # This specific proper coloring violates deterministic transitions.
    assert (c[0], b[0]) == (c[7], b[7]) == ("1", "1")
    assert (c[1], c[8]) == ("3", "4")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. The checks use assertions.")
    main()
