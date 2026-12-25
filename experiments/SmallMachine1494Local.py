"""Exclude three-bit ties on 1494 with a disagreement span of at most ten.

Run python3 -B experiments/SmallMachine1494Local.py from the repository root.
Claude's strip.py supplies the factor closure and transfer.py the scanner maps.

Cancel the common suffix of two columns agreeing on stack inputs 0..7.
The common prefix permutes the eight low-bit residues, so the two intervening
blocks must agree modulo 256 on at least one input in each residue. This is
necessary at every starting width since each state copies or complements
the current bit. The separate full-row argument lifts E_3 to stack agreement.
"""
from itertools import combinations
from pathlib import Path
import sys

from SmallMachineArithmetic import require

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude/review/checks/merged-search"))
import strip
from transfer import load, stack

A, B, C = range(3)


def covers(f, g):
    """Discard each impossible residue as soon as a low bit disagrees."""
    for r in range(8):
        possible = [r]
        for bits in range(3, 9):
            modulus = 1 << bits
            hits = [t for t in possible if (f[t] - g[t]) % modulus == 0]
            if not hits:
                return False
            if bits < 8:
                possible = hits + [t + modulus for t in hits]
    return True


def main():
    load(1494)
    action = [bytes(stack([q], y) % 256 for y in range(256)) for q in (A, B, C)]

    def table(w):
        values = bytes(range(256))
        for q in w:
            values = values.translate(action[q])
        return values

    print("span factors pairs survivors")
    total = 0
    survivors = []
    for m in range(1, 11):
        # At the first column containing all m tick positions the factor
        # belongs to U(m-1). Each column to its right applies one cell D.
        words = sorted(strip.closure(strip.U(m - 1)))
        maps = {w: table(w) for w in words}
        count = 0
        before = len(survivors)
        for u, v in combinations(words, 2):
            if u[0] == v[0] or u[-1] == v[-1]:
                continue
            count += 1
            if covers(maps[u], maps[v]):
                survivors.append((u, v))
        print(m, len(words), count, len(survivors) - before)
        total += count

    u, v = (A,) * 8 + (C, B), (C, B) + (A,) * 8
    require(total == 148002 and survivors == [(u, v)], (total, survivors))
    f, g = table(u), table(v)
    hits = {t for t in range(256) if f[t] == g[t]}
    require(hits == {t for t in range(256) if (stack(u, t) - stack(v, t)) % 256 == 0},
            "byte composition disagrees with full scan")
    counts = [sum(t % 8 == r for t in hits) for r in range(8)]
    require(counts == [32, 4, 32, 8, 32, 4, 32, 4], counts)

    # The two initial Cs lie eight positions apart. A previous non-A would
    # force both distances to be 2 mod 3, so the common prefix is all As.
    # It commutes with A and preserves odd parity.
    require((u.index(C) - v.index(C)) % 3 != 0 and [stack([A], t) for t in (5, 3, 1)] == [3, 1, 7],
            "gap or odd orbit check failed")
    remaining = [0] * 4
    for y in range(1, 256, 2):
        require(action[A][y] % 2 == 1, ("lost odd parity", y))
        t = y
        for i in range(4):
            if t not in hits:
                break
            remaining[i] += 1
            t = action[A][t]
    require(remaining == [20, 8, 4, 0], remaining)
    print("AAAAAAAACB / CBAAAAAAAA hits by residue:", counts)
    print("Odd starts remaining after 1, 2, 3, 4 tests:", remaining)


if __name__ == "__main__":
    main()
