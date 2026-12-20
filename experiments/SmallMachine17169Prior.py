"""Look for the 17169 map and related sequences in the public OEIS term fields.

See notes/17169-prior-art.md for the pinned data and reproduction command.
Read concatenated OEIS .seq files on stdin. No database records are stored.
Matches are leads to inspect, and a negative search does not prove novelty.
"""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import count, islice
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude" / "machines"))
from show import dec, step

STARTS = range(5)


def f(x):
    if not x:
        return 0
    q, r = divmod(x, 4)
    return 2 * f(2*q) if r in (0, 3) else 4 * f(q) + 3


def expand(x):
    return int(format(x, "b").replace("1", "11"), 2)


def compress(y):
    x = int(format(y, "b").replace("11", "1"), 2)
    if expand(x) != y:
        raise ValueError("Input outside the even-run language")
    return x


def sequences(length):
    n = length + max(STARTS)
    fib = list(islice((i for i in count() if not (i & (i << 1))), 256))
    rank = {z: i for i, z in enumerate(fib)}
    table = dec(17169, 3)
    for x in range(4096):
        if f(x) != step(table, 3, x):
            raise ValueError(f"Decoder mismatch at {x}")
    for c in (5022, 28935):
        rows = dec(c, 3)
        yield str(c), [step(rows, 3, x) for x in range(n)]
    for name, fn in [
        ("F", f),
        ("F/3", lambda x: f(x)//3),
        ("E^-1 F", lambda x: compress(f(x))),
        ("E^-1 F E", lambda x: compress(f(expand(x)))),
    ]:
        for label, factor, offset in [("n", 1, 0), ("2n", 2, 0), ("2n+1", 2, 1)]:
            yield f"{name}({label})", [fn(factor*x + offset) for x in range(n)]
    yield "undropped", [2*f(i) + 1 for i in range(n)]
    yield "second iterate", [f(f(i)) for i in range(n)]
    yield "F(3n)/3", [f(3*i)//3 for i in range(n)]
    yield "fibbinary index of F(n)/3", [rank[f(i)//3] for i in range(n)]
    image = [3*z for z in fib[:n]]
    yield "F on ordered image", [f(y) for y in image]
    yield "F on ordered image / 3", [f(y)//3 for y in image]
    yield "conjugate on image indices", [rank[f(y)//3] for y in image]
    yield "control D", fib[:n]
    yield "control 3D", image
    yield "control E", [expand(i) for i in range(n)]


def records(stream):
    code, parts = None, []
    for line in stream:
        tag = line[:2]
        if tag == b"%S":
            if code is not None:
                yield code, b"".join(parts)
            code, parts = line[3:10], [line[11:].strip()]
        elif tag in (b"%T", b"%U"):
            if line[3:10] != code:
                raise ValueError(f"Misaligned continuation of {code}")
            parts.append(line[11:].strip())
    if code is not None:
        yield code, b"".join(parts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, choices=(8, 12), default=12)
    length = parser.parse_args().length
    data = dict(sequences(length))
    labels = defaultdict(set)
    for name, values in data.items():
        for i in STARTS:
            key = ",".join(map(str, values[i:i+length])).encode()
            labels[key].add(name)
    # Lookahead permits overlapping matches. Commas enforce whole terms.
    pattern = re.compile(rb",(?=(" + b"|".join(labels) + rb"),)")
    hits = defaultdict(set)
    total = eligible = 0
    for code, terms in records(sys.stdin.buffer):
        total += 1
        if terms.count(b",") + 1 < length:
            continue
        eligible += 1
        for match in pattern.finditer(b"," + terms + b","):
            for name in labels[match[1]]:
                hits[name].add(code.decode())
    print(f"{total} entries, {eligible} with at least {length} terms")
    for name in data:
        print(name, sorted(hits[name]))
    for name, code in [("control D", "A003714"), ("control 3D", "A277335"),
                       ("control E", "A088698")]:
        if code not in hits[name]:
            raise ValueError(f"Missing positive control {code}")


if __name__ == "__main__":
    main()
