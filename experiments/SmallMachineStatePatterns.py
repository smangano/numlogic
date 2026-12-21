"""Verify the incoming-state pattern examples on the 14 fast scanners.

Run python3 -B experiments/SmallMachineStatePatterns.py.  No solver needed.
The argument and original Z3 replay are on the board at e888ea8, line 11030.
"""
from collections import Counter

from SmallMachine315Evidence import tick
from SmallMachineArithmetic import dec, prefix, require, step


# (code, cyclic seed, return time). Least periods are immaterial.
CYCLES = [(c, 0, 2) for c in (13814, 13815, 13820, 14031, 14247, 14252)] + [
    (9450, 2, 2), (10134, 2, 2), (40338, 2, 4), (40554, 2, 5),
    (23649, 15, 3), (1494, 0x1d3cbdf3575, 12), (40374, 682, 10),
]
# Four ticks from the direct argument. The count subset came from a Z3
# core. These lists need not be smallest.
MASK = [12, 36, 54, 33]
COUNT = [1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 16, 21, 22, 24, 32, 33, 36,
         37, 44, 48, 54, 56, 66, 72, 108, 133, 135, 141, 147, 149, 176, 200, 218]
TABLE = dec(315, 3)


def rounded(x):
    w = x.bit_length()
    return w + w % 2


def check_cycles():
    for code, seed, period in CYCLES:
        table, x = dec(code, 3), seed
        heights = set()
        for _ in range(period):
            heights.add(rounded(x))
            x = step(table, 3, x)
        # Changing rounded width implies ordinary width changes too.
        require(x == seed and len(heights) > 1, code)
    print(f"{len(CYCLES)} cycles with varying rounded width")


def constraints(inputs, mask):
    """Each row is a lower bound on an integer linear form in Boolean marks."""
    rows = []
    for x in inputs:
        y = tick(x)
        require(y == step(TABLE, 3, x), x)
        terms = Counter()
        for word, sign in ((x, 1), (y, -1)):
            for i in range(word.bit_length()):
                q, _ = prefix(TABLE, i, word)
                # The part of the word at and above i, in scan order.
                rest = format(word, "b")[::-1][i:]
                terms[q, rest] += sign * (2**i if mask else 1)
        rows.append(({v: a for v, a in terms.items() if a},
                     int(rounded(y) > rounded(x))))

    if mask:
        # Equality of (state, remaining word) alone suffices for the mask.
        return rows

    # A complete match cannot disappear when more high bits are appended.
    # Unseen variables need no constraints to establish impossibility.
    keys = sorted({v for terms, _ in rows for v in terms})
    for v in keys:
        for w in keys:
            if v != w and v[0] == w[0] and w[1].startswith(v[1]):
                rows.append(({v: -1, w: 1}, 0))
    return rows


def refute(rows, fixed):
    """Count impossible leaves. Raise if any branch satisfies every row."""
    while True:
        before = len(fixed)
        choices = Counter()
        for terms, bound in rows:
            free = {k: a for k, a in terms.items() if k not in fixed}
            best = sum(a * fixed[k] for k, a in terms.items() if k in fixed)
            best += sum(max(a, 0) for a in free.values())
            slack = best - bound
            if slack < 0:
                return 1
            if slack >= sum(map(abs, free.values())):
                continue  # Even the worst completion meets this bound.
            for k, a in free.items():
                # Choosing the other value would lose more than the slack.
                if abs(a) > slack:
                    fixed[k] = int(a > 0)
                choices[k] += 1
        if len(fixed) == before:
            break
    require(choices, ("satisfying partial assignment", fixed))
    k = max(choices, key=choices.get)
    return sum(refute(rows, {**fixed, k: bit}) for bit in (0, 1))


if __name__ == "__main__":
    check_cycles()
    # The low three bits and their incoming states survive 6 -> 9 -> 14.
    require(tick(6) == 9 and tick(9) == 14 and 14 % 8 == 6, "plain width")
    for inputs, mask in ((MASK, True), (COUNT, False)):
        leaves = refute(constraints(inputs, mask), {})
        print(f"315 {'mask' if mask else 'count'}: {len(inputs)} ticks, "
              f"contradictory leaves = {leaves}")
