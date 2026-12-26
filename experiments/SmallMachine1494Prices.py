"""Replay the pricing obstructions for 1494. No solver or third-party packages.

The logs supply examples only. The final two-word certificate needs neither
the logs nor the discovery procedure. See notes/1494-prices.md.
"""
from collections import Counter
from pathlib import Path

LOGS = Path(__file__).resolve().parents[1] / "claude/review/checks/structure-1494"
WAITS = (1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2)
SMALL = ("CACACBAAAAAAACACBBBBACBA", "CACACBAAAAAAACACBBBBAAAACAAA")


def valid(w):
    last = None
    for i, a in enumerate(w):
        if a != "A":
            if last is not None and "ABC".index(a) != (i - last) % 3:
                return False
            last = i
    return bool(w) and w[0] in "BC"


def send(w, bit=0):
    out = []
    for a in w:
        out.append(("ACA", "BAA")[bit]["ABC".index(a)])
        bit ^= a != "A"
    return "".join(out) + "A"


def column(x):
    w = "A"
    while x:
        w = send(w, x % 2)
        x //= 2
    assert w.startswith("A")
    return w[1:]


def period(w):
    """As in the Lean checker, require no extra arrival before tick 20."""
    assert valid(w)
    for wait in WAITS:
        raw = send(w)
        w = raw.lstrip("A")
        if not w or len(raw) - len(w) != wait:
            return None
    assert valid(w)
    return w if send(w).startswith("A") else None


def records():
    for line in (LOGS / "qstay-rule.log").read_text().splitlines():
        if line.startswith("W "):
            fields = line.split()
            yield ("word", int(fields[1])), fields[-1], int(fields[6])
    for line in (LOGS / "qwidth-1494.log").read_text().splitlines():
        if "witness 0x" in line:
            fields = line.split()
            ticks, x = int(fields[4]), int(fields[9], 16)
            if ticks >= 2:
                yield ("row", x), column(x), ticks


def transitions():
    for source, w, ticks in records():
        for i in range((ticks - 2) // 18):
            image = period(w)
            assert image and len(image) == len(w) + 3, (source, i)
            yield (*source, i), (w, image)
            w = image
        assert period(w) is None, source


def features(w):
    counts = Counter()
    bit = gap = 0
    for i, a in enumerate(w + "$"):
        counts[w[max(0, i - 2):i], bit, gap, a] += 1
        bit ^= a != "A"
        gap = gap + 1 if a == "A" else 0
    return counts


def terminal(w):
    return next(t for t in features(w) if t[-1] == "$")


def check_balance(pairs, loops):
    # Add equal multisets on opposite sides to keep all negative differences.
    left, right = Counter(), Counter()
    for w, image in pairs:
        assert period(w) == image
        left.update(features(image))
        right.update(features(w))
    for prefix, block in loops:
        assert valid(prefix) and valid(prefix + block)
        assert terminal(prefix + block) == terminal(prefix)
        left.update(features(prefix))
        right.update(features(prefix + block))
    assert left == right, (left - right, right - left)


def logged_examples():
    data = dict(transitions())
    pairs = set(data.values())
    assert len(pairs) == 222
    print(len(pairs), "distinct full periods from the two witness logs")

    # Level 1. Each surplus letter can be repeated in a rule word.
    w = "CACAAAAAA"
    image = period(w)
    assert (w, image) in pairs and Counter(image) == Counter(w) + Counter("ABB")
    print("Letters:", w, "->", image)

    # Level 2. Extending the final B run preserves both ends and
    # adds three copies of the same BB -> B transition.
    w, image = data["word", 36, 1]
    assert w.endswith("BBBA") and image == w[:-1] + "BBBA"
    print("Factors through length three:", w, "->", image)

    # Level 3. First five keys name rule widths, last seven name row seeds.
    # The final coordinate of each key is the zero-based period number.
    keys = [
        ("word", 36, 1), ("word", 38, 1), ("word", 42, 2),
        ("word", 45, 1), ("word", 45, 2),
        ("row", 47940743, 0), ("row", 122384858, 0), ("row", 224083967, 0),
        ("row", 25035539327, 1), ("row", 209610323871, 1),
        ("row", 429758548425534, 0), ("row", 7827924041544703, 1),
    ]
    loop = "AAAACBAAAACBACACBAAABBAAABBBBBBBBBBB"
    check_balance([data[k] for k in keys], [("BB", loop)])
    print("Combined reader: 12 logged periods add one loop of length", len(loop))


def compact_example():
    pairs = [(w, period(w)) for w in SMALL]
    check_balance(pairs, [("CA", "CACA"), ("CBB", "BB")])
    for w, image in pairs:
        print(f"{w} ({len(w)}) -> {image} ({len(image)})")
    print("Combined reader: two periods add CACA and BB, including end charges")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are checked.")
    logged_examples()
    compact_example()
