"""Exact arithmetic for the single retained bit in notes/1494-weighted-strip.md.

This checks two conditional rows from tick one, not an empirical transition
matrix. The geometric run law and the conditioning are explained in the note.
"""

from collections import Counter
from fractions import Fraction as F


def cell(state, bit):
    digit = 1494 // 6 ** (2 * state + bit) % 6
    return divmod(digit, 2)


def outcome(state, length):
    """Scan the zero below a run of ones, then the run and the zero padding."""
    # The bit just below the scanned zero is necessarily 1 in states B and C.
    # In A it is immaterial. Use 0 as the representative in that case.
    bits = [int(state != 0)]
    for bit in [0] + [1] * length + [0, 0]:
        state, written = cell(state, bit)
        bits.append(written)
    assert state == 0
    while not bits[-1]:
        bits.pop()
    # Compare the output after one bit is dropped with the input segment.
    gain = len(bits) - 1 - (length + 2)
    return gain, bits[-2]


def geometric_residues(modulus):
    """Residues of the number of consecutive fair ones before the first zero."""
    return [F(1, 2 ** (i + 1)) / (1 - F(1, 2**modulus)) for i in range(modulus)]


def check():
    law = geometric_residues(3)
    assert law == [F(4, 7), F(2, 7), F(1, 7)]
    rows = [Counter(), Counter()]
    for state, p in enumerate(law):
        rows[0][outcome(state, 1)] += p
        # For a prior G the length is 3 times a positive integer.
        # Check one odd and one even representative. The two-step recurrence
        # on a run after the zero is justified separately in the note.
        rows[1][outcome(state, 3)] += p * F(8, 9)
        rows[1][outcome(state, 6)] += p * F(1, 9)
    assert rows[0] == {(1, 1): F(5, 7), (-2, 1): F(2, 7)}
    assert rows[1] == {(1, 1): F(2, 3), (-2, 0): F(1, 3)}

    # At tick one, bit 0 means the run immediately below the initial
    # leading 1 had exactly one output one before its first zero.
    pi = [F(1, 4), F(3, 4)]
    mass = Counter()
    drift = F(0)
    for b, row in enumerate(rows):
        for (gain, nxt), prob in row.items():
            mass[nxt] += pi[b] * prob
            drift += pi[b] * prob * gain
    assert [mass[0], mass[1]] == pi
    first = law[0] - 2 * (law[1] + law[2])
    assert (first, drift) == (F(-2, 7), F(1, 28))
    print("comparison chain: first mean", first, "later mean", drift)


if __name__ == "__main__":
    check()
