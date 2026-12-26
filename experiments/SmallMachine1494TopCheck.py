"""Replay the obstruction in lean/SmallMachine1494TopPrices.lean.

Find the longest common high prefix on a rising pair in the recorded
Q witness segments. No optimality over unrecorded rows is claimed.
The proof needs only one 18-tick path and checks it directly in Lean.
"""

from pathlib import Path

from SmallMachine1494Pairs import scan

LOG = (Path(__file__).resolve().parents[1]
       / "claude/review/checks/structure-1494/qwidth-1494.log")


def segment(seed, ticks):
    rows = [seed]
    for _ in range(ticks):
        rows.append(scan(0, rows[-1]) >> 1)
    return rows


def best_pair():
    """Compare all earlier/later pairs within each logged segment."""
    best = (0,)
    count = 0
    for line in LOG.read_text().splitlines():
        if "witness 0x" not in line:
            continue
        count += 1
        fields = line.split()
        seed = int(fields[9], 16)
        rows = segment(seed, int(fields[4]))
        for j, y in enumerate(rows):
            for i, x in enumerate(rows[:j]):
                gain = y.bit_length() - x.bit_length()
                if gain > 0:
                    common = x.bit_length() - (x ^ (y >> gain)).bit_length()
                    if common > best[0]:
                        best = common, seed, i, j
    assert count == 58  # The width-one entry has no seed.
    return best


def verify():
    k, seed, i, j = best_pair()
    assert (k, seed, i, j) == (61, 0x1e6da0363a6e6ec, 82, 100)
    rows = segment(seed, j)[i:]
    first, last = rows[0], rows[-1]
    assert first == 1075721467072150707008 and last == 8605771736577205654566
    assert min(x.bit_length() for x in rows) == 68
    assert (first.bit_length(), last.bit_length()) == (70, 73)
    # These comparisons are the finite part of the Lean check. Any
    # differences must lie at positions 62..74 counting the high bit as
    # position 1. Appending equal numbers of zeros leaves positions intact.
    def view(x):
        assert 61 <= x.bit_length() <= 74
        return x.bit_length(), x >> (x.bit_length() - k)

    for x, y in zip(rows, rows[1:]):
        assert view(scan(0, x)) == view(2*y)
    assert view(last) == view(8*first)
    print(f"Seed {seed:#x}, ticks {i}..{j}, common high bits {k}.")
    print(f"{first} -> {last} in {j-i} ticks, width 70 -> 73.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this check.")
    verify()
