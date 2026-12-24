"""Small deterministic-reader size test. See notes/countdown-prefixes.md.

python3 -B experiments/SmallMachineCountdown.py [--write]
"""
import argparse
import csv
from functools import lru_cache
from io import StringIO
from pathlib import Path
from time import monotonic

from SmallMachineArithmetic import dec, prefix, require, zero_tail

OUTPUT = Path(__file__).resolve().parents[1] / "results" / "countdown-prefixes.csv"
FIELDS = "code positive negative suffix seed yes_i yes_y no_i no_y entry period".split()
LIMIT = 14
PREFIX_LIMIT = 12
GOAL = 17
CHECKPOINTS = {2**k - 1 for k in (6, 8, 10, 12, LIMIT)}


def scanner(code):
    table = dec(code, 3)
    tail = zero_tail(table)

    @lru_cache(None)
    def tick(y):
        # Include at least one digit to discard the first output even on zero.
        k = max(1, y.bit_length())
        q, z = prefix(table, k, y)
        return z + (tail[q] << (k-1))

    return tick


def word(i, y):
    bits = (format(y, "b")[::-1] if y else "").ljust(i, "0")
    return bits[:i] + "#" + bits[i:]


def control(code):
    """The existing Lean Tail predicate as a complete five-state DFA."""
    tick = scanner(code)
    # Columns 0, 1, #. State 0 = empty or last 1 before #. State 2 is final.
    transitions = ((1, 0, 2), (1, 0, 4), (3, 4, 4), (4, 2, 4), (4, 4, 4))

    def accept(w):
        q = 0
        for ch in w:
            q = transitions[q]["01#".index(ch)]
        return q == 2

    accepted = 0
    for x in range(1 << 10):
        require(accept(word(x.bit_length(), x)), ("initial", code, x))
        for i in range(11):
            if not accept(word(i, x)):
                continue
            accepted += 1
            if i:
                require(accept(word(i-1, tick(x))), ("advance", code, i, x))
            else:
                require(tick(tick(tick(x))) == tick(x), ("return", code, x))
    print(code, "control: initial 1024, accepted", accepted, "of", 11 * 1024)


def orbit(tick, y):
    seen = {}
    while y not in seen:
        if len(seen) >= 256:
            raise RuntimeError("Orbit unresolved. No label assigned.")
        seen[y] = len(seen)
        y = tick(y)
    return seen[y], len(seen) - seen[y]


def search(code, slack):
    until = monotonic() + 60
    tick = scanner(code)

    @lru_cache(None)
    def entry(y):
        return orbit(tick, y)

    @lru_cache(None)
    def negative(w):
        i = w.index("#")
        bits = w[:i] + w[i+1:]
        y = int(bits[::-1] or "0", 2)
        if y.bit_length() > LIMIT or word(i, y) != w:
            return None
        mu, period = entry(y)
        if mu > i + slack:
            return i, y, mu, period
        return None

    def edge(u, v, examples):
        for yes, no in ((u, v), (v, u)):
            for suffix, source in examples[yes].items():
                other = negative(no + suffix)
                if other is not None:
                    return [code, yes, no, suffix, *source, *other]
        return None

    for terminal in (True, False):
        examples = {}
        # Use positive starting seeds only. Zero can still occur at the cut.
        for seed in range(1, 1 << LIMIT):
            n = seed.bit_length()
            y = seed
            for i in range(n, -1, -1):
                if (not terminal or i == 0) and y.bit_length() <= LIMIT:
                    w = word(i, y)
                    # Only prefixes already containing the marker. No
                    # incompatibility relies on a syntactically invalid word.
                    for cut in range(i+1, min(len(w), PREFIX_LIMIT)+1):
                        examples.setdefault(w[:cut], {}).setdefault(w[cut:], (seed, i, y))
                if i:
                    y = tick(y)
            require(entry(y)[0] <= slack, ("deadline", code, seed, y, entry(y)))
            if monotonic() > until:
                raise RuntimeError(f"{code}: time cap, inconclusive")
            if seed not in CHECKPOINTS:
                continue
            # A greedy clique is enough for a lower bound. Never interpret
            # missing edges or an unsuccessful search as an upper bound.
            vertices, rows = [], []
            for u in sorted(examples, key=lambda p: (-len(examples[p]), len(p), p)):
                if monotonic() > until:
                    raise RuntimeError(f"{code}: time cap, inconclusive")
                new = []
                for v in vertices:
                    row = edge(u, v, examples)
                    if row is None:
                        break
                    new.append(row)
                else:
                    vertices.append(u)
                    rows.extend(new)
                    if len(vertices) == GOAL:
                        break
            print(code, "terminal" if terminal else "mixed", "through width", n,
                  "clique", len(vertices), "edges", len(rows), flush=True)
            if len(vertices) == GOAL:
                return rows
    raise RuntimeError(f"{code}: sample exhausted, inconclusive")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for code in (14252, 9450):
        control(code)
    data = StringIO()
    writer = csv.writer(data, lineterminator="\n")
    writer.writerow(FIELDS)
    for code, slack in ((13815, 3), (40374, 4)):
        writer.writerows(search(code, slack))
    if args.write:
        OUTPUT.write_text(data.getvalue())
    else:
        require(OUTPUT.read_text() == data.getvalue(), "Certificate changed")
    print("Checked", OUTPUT.name)


if __name__ == "__main__":
    main()
