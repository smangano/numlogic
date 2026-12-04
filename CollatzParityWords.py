"""Construct a merging parity word inside a prescribed dyadic residue class."""

from dataclasses import dataclass
from sys import argv


@dataclass(frozen=True)
class MergerWord:
    residue: int
    left: str
    right: str

    @property
    def steps(self):
        return len(self.left)

    @property
    def modulus(self):
        return 1 << self.steps


def forcing_word(level, offset, prefix=0, bits=0):
    """Refine x = prefix mod 2**bits so x and 3**level*x+offset merge.

    At each step the two iterates are integer affine functions of the
    unassigned high bits of x. Their odd slopes ensure that the next bit
    selects either parity for the base.
    """
    if level < 0 or bits < 0 or not 0 <= prefix < (1 << bits):
        raise ValueError("Expected nonnegative level and a valid dyadic prefix")

    pair = [(1, 0), (3**level, offset)]
    words = [[], []]
    residue = 0

    def advance(bit):
        nonlocal residue
        residue += bit << len(words[0])
        for side, (slope, constant) in enumerate(pair):
            value = slope * bit + constant
            parity = value % 2
            words[side].append(str(parity))
            if parity:
                pair[side] = 3 * slope, (3 * value + 1) // 2
            else:
                pair[side] = slope, value // 2

    for position in range(bits):
        advance((prefix >> position) % 2)

    while pair[0] != pair[1]:
        # Orient by slope, then by offset. In this orientation the second
        # value is a power of three times the base plus the displacement.
        (base_slope, base_offset), (other_slope, other_offset) = sorted(pair)
        displacement = other_offset - (other_slope // base_slope) * base_offset
        if base_slope != other_slope:
            # Keep the second value even until its slope advantage falls.
            # At zero displacement, a common odd step makes it nonzero.
            choices = (displacement % 2 if displacement else 1,)
        elif displacement % 2 == 0:
            choices = (0,)
        elif displacement == 1:
            choices = (0, 0, 1)
        elif displacement % 4 == 1:
            choices = (1, 1)
        else:
            choices = (0, 1)

        # At equal slopes the two-step choices reduce the displacement
        # magnitude to (3a+1)/4 or (3a-1)/4. The unit shift uses 001.
        for parity in choices:
            _, current_base_offset = min(pair)
            advance((parity - current_base_offset) % 2)

    return MergerWord(residue, *map("".join, words))


if __name__ == "__main__":
    if len(argv) not in (3, 5):
        raise SystemExit(f"Usage: {argv[0]} LEVEL OFFSET [PREFIX BITS]")
    result = forcing_word(*map(int, argv[1:]))
    print(f"x = {result.residue} mod 2^{result.steps}")
    print(f"left  {result.left}")
    print(f"right {result.right}")
