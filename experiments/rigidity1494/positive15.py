"""A positive control for the local test, independent of a SAT solver.

The 73-letter v from the earlier depth-15 test has a 15-color assignment
found with Z3. Verify its record schedule and every same-color splice
using arithmetic on all low endings. Color names are hexadecimal digits.
"""
from collections import Counter
from itertools import product

from free_bit import scan
from symbolic_cuts import raw_filter
from twelve import SUFFIX

WORD = SUFFIX + "3000"
COLORS = "9d5b381ac451abd007ce40781c4523e4596b381abd1aceac4596abd00007c4522381ab3e40"


def main():
    assert len(COLORS) == len(WORD)+1 and set(COLORS) == set("0123456789abcde")
    x = 0
    records = []
    for i, a in enumerate(map(int, WORD), 1):
        assert a // 2 == x % 2 and x < 32768
        x = scan(a % 2, x) // 2
        if x.bit_length() > len(records):
            assert x.bit_length() == len(records)+1
            records.append(i)
    assert x == 59770 and records[0] == 1 and len(records) == 16
    gaps = [b-a for a, b in zip(records, records[1:])]
    assert max(gaps) <= 19
    run = raw_filter(15)
    f, b = run(WORD), run(WORD, True)
    checks = Counter()
    for i, j in product(range(len(COLORS)), repeat=2):
        if COLORS[i] != COLORS[j]:
            continue
        assert f[i] & b[j]
        checks["splices"] += 1
        if max(i,j) < len(WORD) and WORD[i] == WORD[j]:
            assert COLORS[i+1] == COLORS[j+1]
            checks["successors"] += 1
    print("gaps", gaps, "maximum", max(gaps), "15 colors", checks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the certificate.")
    main()
