"""Exact replay of k=2,3 on 1494. Run with python3 -B from the repository root.

Check explicit feasible weights for tropical.py on the corrected sample.
Only the standard library is needed. All charges are numerators over three.
"""
import sys
from collections import Counter
from pathlib import Path

import SmallMachine1494Prices as logs
from SmallMachine1494Pairs import scan

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude/review/checks/q-prices"))
import verify as q

Q = "SGGSGGSGGGSGGGSGGG"
LOOPS = (4032, 960, 1301, 13576)
# (terminal, per-letter). Component 0 certifies the first short period.
TWO = ((103, -1), (0, 0))
THREE = ((145, -2),) + TWO


def small_words():
    """As in search.real_periods, extend each distinct column once per bit.
    At the last bit only extensions by one give inputs of the stated width.
    """
    cols = {()}
    for _ in range(31):
        top = {q.extend(w, 1) for w in cols}
        cols = top | {q.extend(w, 0) for w in cols}
        for col in sorted(top):
            if col[0] == q.A:
                w = col[1:] + (q.A,)
                if q.period(w) is not None:
                    yield w


def wide_rows():
    """Check each stay in the original clock, including its first mismatch."""
    seen = set()
    for line in (logs.LOGS / "qrows-two-periods.txt").read_text().splitlines():
        width, ticks, seed = line.split()
        x, stay = int(seed, 16), int(ticks)
        assert x not in seen and x.bit_length() == int(width) and stay >= 36
        seen.add(x)
        y = x
        for t in range(stay + 1):
            z = scan(0, y) >> 1
            delta = 1 if Q[t % len(Q)] == "G" else -2
            assert (z.bit_length() - y.bit_length() == delta) == (t < stay), (seed, t)
            y = z
        w = q.real_word(x)
        assert w is not None and q.name(w) == logs.column(x)
        yield w, stay


def periods(w):
    """Restart after 18 ticks. The guard extends through 20 ticks each time."""
    while (image := q.period(w)) is not None:
        assert logs.period(q.name(w)) == q.name(image)
        yield w, image
        w = image
    assert logs.period(q.name(w)) is None


def totals(items, prices):
    """Charge the actual reader items, including short contexts and the end."""
    return [sum(t if letter is None else a for memory, letter in items)
            for t, a in prices]


def values(w, prices):
    result = totals(q.items(w)[0], prices)
    assert result == [t + a * len(w) for t, a in prices]
    return result


def verify_sample(pairs, first, prices):
    assert all(abs(c) <= 3 * 50 for component in prices for c in component)
    assert values(first, prices)[0] == max(values(first, prices))
    for b in LOOPS:
        loop, *_ = q.family(b, False)
        assert max(totals(list(loop.elements()), prices)) == 0

    wins, drops = Counter(), Counter()
    for w, image in pairs:
        assert q.period(w) == image and len(image) == len(w) + 3
        src, dst = values(w, prices), values(image, prices)
        j = src.index(max(src))
        assert all(src[j] >= d + 3 for d in dst), (w, src, dst)
        wins[j] += 1
        drops[src[j] - max(dst)] += 1
    assert min(drops) == 3
    print(f"k={len(prices)}  first maximizing component: {sorted(wins.items())}"
          f"  drops (numerator, count): {sorted(drops.items())}")

    x = 13576 << 89
    w = q.real_word(x)
    image = q.period(w)
    assert image is not None and (len(w), len(image)) == (103, 106)
    assert max(values(w, prices)) == max(values(image, prices)) == 0
    print(f"k={len(prices)}  {x:#x}: 103 -> 106, price 0 -> 0")


def run():
    small = list(small_words())
    assert sum(len(w) <= 28 for w in small) == 286
    assert len(small) == len(set(small)) == 803 and len(small[0]) == 13
    short = [list(periods(w)) for w in small]
    assert sum(len(seq) >= 2 for seq in short) == 12
    short_pairs = {p for seq in short for p in seq}
    print("through 31 bits: 803 starts, 12 pass twice,", len(short_pairs), "distinct transitions")

    wide, by_depth, hist = set(), [], Counter()
    for w, stay in wide_rows():
        seq = list(periods(w))
        assert len(seq) == (stay - 2) // 18
        assert (len(seq) == 1) == (stay == 37)
        hist[len(seq)] += 1
        for i, pair in enumerate(seq):
            if i == len(by_depth):
                by_depth.append(set())
            by_depth[i].add(w)
            wide.add(pair)
    assert sum(hist.values()) == 11034 and hist[1] == 6707
    assert [len(level) for level in by_depth[:2]] == [5540, 2126]
    assert sum(k * count for k, count in hist.items()) == 16330
    assert len(wide) == 6574
    print("wide rows by number of successful periods:", sorted(hist.items()))
    print("distinct initial words surviving each depth:", [len(s) for s in by_depth])
    print("wide: 16330 period occurrences,", len(wide), "distinct transitions")

    logged = {(q.letters(w), q.letters(image)) for _, (w, image) in logs.transitions()}
    assert len(logged) == 222 and len(wide & logged) == 56
    pairs = short_pairs | wide | logged
    assert len(pairs) == 7517 and max(len(w) for w, _ in pairs) == 100
    # The same constraints still contain both of Claude's k=1 obstructions.
    for cert in (q.REAL, q.START_ONLY):
        assert all(q.real_word(x) in small for _, x in cert["periods"])
        assert all(b in LOOPS for _, b in cert["loops"])
    print("including 222 logged transitions, union:", len(pairs), "distinct transitions")
    for prices in (TWO, THREE):
        verify_sample(pairs, small[0], prices)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to verify the certificates.")
    run()
