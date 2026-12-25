"""Independent replay of seed zero (index 0, not value 0) for each PR 77 cell.

Use 10-bit chunks with an explicit zero block, exact rational interpolation
and Python's sample variance. Check the primary implementation before rounding.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import groupby
from statistics import mean, variance

import TransientComparison as panel


@lru_cache(None)
def reference(name):
    if name == "7x/8":
        return lambda x: x - (x+7)//8
    if name in ("3x+1", "3x-1"):
        return lambda x: (3*x + int(name[2:])) >> 1 if x % 2 else x >> 1

    # Decode the six base-six digits directly. An additional block of
    # zeroes is more than enough to flush the three-state scanner.
    code = int(name)
    block = []
    for key in range(3*1024):
        state, word = divmod(key, 1024)
        out = 0
        for pos in range(10):
            digit = code // 6**(2*state + word % 2) % 6
            state, bit = divmod(digit, 2)
            out |= bit << pos
            word >>= 1
        block.append((state*1024, out))

    def tick(x):
        state = y = 0
        for j in range(0, x.bit_length()+10, 10):
            state, output = block[state + ((x >> j) & 1023)]
            y |= output << j
        panel.require(block[state][1] == 0, "nonquiet high tail")
        return y // 2

    return tick


def vr(y, q):
    increments = [b-a for a, b in zip(y, y[1:])]
    var = variance(increments)
    if not var:
        return None
    avg = mean(increments)
    ms = mean((b-a-q*avg)**2 for a, b in zip(y, y[q:]))
    return ms / (var * q * (1-Fraction(q, len(increments))))


def interpolate(x):
    if not x:
        return Fraction(0)
    k = x.bit_length()-1
    return k + Fraction(x, 2**k)


def check(name, n, seed):
    tick = reference(name)
    path = [seed]
    distinct = {seed}
    entry = None
    for t in range(1, 16*n+1):
        x = tick(path[-1])
        path.append(x)
        if x in distinct:
            entry = path.index(x)
            break
        distinct.add(x)

    digest = sha256("".join(f"{x:#x}\n" for x in path).encode("ascii")).hexdigest()
    period = t-entry if entry is not None else None
    status = "unresolved" if not period else ("overlap" if entry <= n+1024 else "before")
    expected = dict(machine=name, n=n, i=0, ticks=t, status=status, mu=entry,
                    first=t if period else None, period=period,
                    minimum=hex(min(path[entry:])) if period else None,
                    audit8=status if t <= 8*n else "unresolved", trace_sha256=digest)
    if status != "overlap":
        states = path[n:n+1025]
        widths = [x.bit_length() for x in states]
        hist = Counter(b-a for a, b in zip(widths, widths[1:]))
        above = [w > widths[0] for w in widths]
        expected.update(initial_width=widths[0], growth=widths[-1]-widths[0],
                        peak=max(widths)-widths[0], first_peak=widths.index(max(widths)),
                        above=sum(above), still_above=int(above[-1]),
                        longest=max((len(list(g)) for b, g in groupby(above) if b), default=0),
                        steps=" ".join(f"{k}:{v}" for k, v in sorted(hist.items())))
        for prefix, readings in (("w", list(map(Fraction, widths))),
                                 ("u", list(map(interpolate, states)))):
            for lag in (2, 16):
                expected[prefix+str(lag)] = vr(readings, lag)

    actual = panel.measure((name, n, 0, seed))
    panel.require(expected == actual, (name, n, "replay differs"))
    return t


if __name__ == "__main__":
    seeds = panel.inputs()
    lengths = [check(name, n, seeds[n, 0]) for name in panel.MACHINES for n in panel.WIDTHS]
    print("Verified", len(lengths), "traces covering", sum(lengths), "ticks.")
