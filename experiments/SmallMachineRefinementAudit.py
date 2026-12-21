"""Independent replay of the small memory obstruction examples.

Run python3 -B experiments/SmallMachineRefinementAudit.py from the root.
Each tuple lists a start, common scanner state and selected times. The
first tuple is for zero price >= one price, the second for the reverse.
No parameter fitting or additional search. See notes/fast-15-refinement.md.
"""

from collections import Counter

WITNESSES = {
    315: ((34, 0, (0, 2, 5, 12, 14)), (21, 0, (1, 3, 7, 11, 13))),
    1494: ((64, 1, (3, 4, 11, 12, 16)), (64, 1, (0, 1, 5, 9, 13))),
    9450: ((31, 1, (0, 1, 2, 3, 4, 5)), (31, 1, (0, 1, 2, 3, 4, 5))),
    10134: ((1, 1, (0, 2)), (1, 1, (0, 2))),
    13814: ((37, 0, (0, 1, 7, 8, 9)), (37, 0, (0, 1, 6, 7, 8, 9, 10))),
    13815: ((4, 0, (1, 2, 3)), (4, 0, (0, 1, 2, 3, 4))),
    13820: ((2, 0, (1, 2, 3, 5, 10)), (2, 0, (1, 2, 3, 4, 5, 9, 10))),
    14031: ((64, 0, (3, 4, 8, 15, 16)), (64, 0, (0, 1, 8, 9, 13))),
    14247: ((4, 0, (1, 2, 3)), (4, 0, (0, 1, 2, 3))),
    14252: ((63, 0, (0, 1, 2, 3, 4, 5, 6)), (63, 0, (0, 1, 2, 3, 4, 5, 6))),
    17262: ((11, 1, (0, 1)), (64, 1, (0, 1, 2, 3, 4, 5, 6))),
    23649: ((64, 2, (1, 2, 3, 4, 5)), (64, 2, (1, 2, 3, 4, 5, 7, 9))),
    40338: ((7, 1, (0, 3, 4)), (16, 1, (0, 5, 8, 9))),
    40374: ((5, 2, (0, 3, 5)), (2, 1, (0, 1, 2, 4))),
    40554: ((7, 1, (0, 1, 2, 6, 10)), (7, 1, (0, 1, 2, 5, 6, 9, 10))),
}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def scan(code, x):
    """Reconstruct the table directly from its six base-6 digits."""
    require(x > 0, (code, x, "comparison through zero"))
    w = x.bit_length()
    q = raw = 0
    for i in range(w + 5):
        if i == w:
            terminal = q
        bit = (x >> i) & 1
        digit = (code // 6**(2*q + bit)) % 6
        q, emitted = divmod(digit, 2)
        raw |= emitted << i
    # Two flush positions followed by three silent positions. With three
    # states, the remaining zero-input path has already entered a silent loop.
    require(raw < 1 << (w + 2), (code, x, "long flush"))
    return terminal, raw >> 1  # drop the very first output


def verify(code, bit, witness):
    x, state, times = witness
    require(0 < x <= 64 and tuple(sorted(set(times))) == times and
            0 <= times[0] <= times[-1] <= 16, (code, witness))
    width = count = 0
    for t in range(times[-1] + 1):
        q, y = scan(code, x)
        if t in times:
            word = format(x, "b")
            new_count = word.count(bit)
            require(q == state and len(word) > width and new_count >= count,
                    (code, bit, witness, t, x))
            width, count = len(word), new_count
        x = y
    return len(times)


def main():
    from SmallMachineRunScreen import FAST  # target IDs only
    require(sorted(WITNESSES) == sorted(FAST) and len(FAST) == 15, "wrong cohort")
    excluded = Counter()
    for code, (zeros, ones) in WITNESSES.items():
        n = min(verify(code, "0", zeros), verify(code, "1", ones))
        print(f"{code:5d}  register values >= {n}, bits >= {(n-1).bit_length()}")
        for bits in range(3):
            if n > 2**bits:
                excluded[bits] += 1
    print("Exclusions for 0, 1 and 2 extra bits:", [excluded[b] for b in range(3)])
    require(excluded == {0: 15, 1: 13, 2: 9}, excluded)


if __name__ == "__main__":
    main()
