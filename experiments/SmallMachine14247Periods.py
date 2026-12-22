"""Exhaustive comparison of period-three factors in scanner 14247 through width 18.

Run python3 -B experiments/SmallMachine14247Periods.py from the repo root.
Each bit width is measured with and without leading zero padding.
"""
from collections import Counter
from itertools import groupby, product
from pathlib import Path
import sys

CLAUDE = Path(__file__).resolve().parents[1] / "claude"
sys.path[:0] = [str(CLAUDE / "machines"), str(CLAUDE / "review" / "checks")]
from lists_14247 import extend


def row(x, width, previous):
    """Scan one row from low to high, independently of extend.

    Keep the state at the cut. Only the low width-1 emitted bits left
    after deletion can influence the remaining states below that cut.
    The six entries are (new state, emission) in A0,A1,B0,B1,C0,C1 order.
    """
    table = ((1, 1), (2, 0), (2, 1), (2, 1), (2, 0), (0, 1))
    q = emitted = 0
    for i in range(width):
        q, bit = table[2*q + ((x >> i) & 1)]
        emitted |= bit << i
    return "ABC"[q] + previous[emitted >> 1]


def lists_by_width():
    previous = [""]
    for n in range(1, 19):
        # The next column adds the high bit. Equal prefixes can share this work.
        nxt = {}
        for word in set(previous):
            states = tuple("ABC".index(q) for q in word)
            for bit in (0, 1):
                nxt[word, bit] = "".join("ABC"[q] for q in extend(states, bit))
        words = [nxt[w, bit] for bit in (0, 1) for w in previous]
        for x, word in enumerate(words):
            if word != row(x, n, previous):
                raise ValueError(f"scanner mismatch at width {n}, input {x}")
        for word in set(words):
            verify_repeats(word)
        yield n, words
        previous = words


def factors(word):
    """At each offset include a final partial block, keeping phases distinct."""
    for i in range(len(word) - 2):
        block = word[i:i+3]
        if block[0] == block[1] == block[2]:
            continue
        stop = i + 3
        while stop < len(word) and word[stop] == word[stop-3]:
            stop += 1
        yield block, i, stop - i


def verify_repeats(word):
    """Check all repeated spans by literal substring search over the 24 triples."""
    measured = Counter()
    for block, _, length in factors(word):
        if length >= 6:
            measured[block] = max(measured[block], length)
    for triple in product("ABC", repeat=3):
        if len(set(triple)) == 1:
            continue
        block = "".join(triple)
        copies = block * (len(word)//3 + 1)
        longest = next((k for k in range(len(word), 5, -1) if copies[:k] in word), 0)
        if measured[block] != longest:
            raise ValueError(f"repetition mismatch for {block} in {word}")


def report(data, exact):
    first, best = {}, {}
    print("\n" + ("Exact input widths" if exact else "Including high zero padding"))
    print(" n lists BCCBCC_lists BCCBCC_seeds BCC_copies BCC_span rotations other constant")
    for n, words in data:
        lo = (1 << (n-1)) if exact else 0
        counts = Counter(words[lo:])
        witness = {}
        for x in range(lo, len(words)):
            witness.setdefault(words[x], x)
        span = Counter()
        constant = 0
        for word in counts:
            constant = max(constant, max(len(list(g)) for _, g in groupby(word)))
            for block, i, length in factors(word):
                span[block] = max(span[block], length)
                if length >= 6:
                    # Least period is three once a nonconstant triple repeats.
                    key = (n, witness[word], i, word)
                    first[block] = min(first.get(block, key), key)
                    entry = (-length, *key)
                    best[block] = min(best.get(block, entry), entry)
        matches = [w for w in counts if "BCCBCC" in w]
        rotations = max(span["CBC"], span["CCB"])
        other = max((k for b, k in span.items() if b not in ("BCC", "CBC", "CCB")), default=0)
        # Spans below six are single blocks with at most a partial second copy.
        print(f"{n:2} {len(counts):5} {len(matches):12} {sum(counts[w] for w in matches):12}"
              f" {span['BCC']//3:10} {span['BCC']:8} {rotations:9} {other:5} {constant:8}")

    print("block  first_double(n,x)  longest  witness(n,x,zero-based offset,list)"
          "  double_lists_and_seeds_at_18")
    for block in sorted(best):
        length, n, x, i, word = best[block]
        at_end = [count for w, count in counts.items() if block*2 in w]
        print(block, first[block][:2], -length, (n, x, i, word), (len(at_end), sum(at_end)))


if __name__ == "__main__":
    levels = list(lists_by_width())
    print(sum(len(words) for _, words in levels), "width-input pairs agree in both scans")
    report(levels, exact=False)
    report(levels, exact=True)
