"""Independent finite evidence for D2.8, without canonical enumeration or graph solving."""
from functools import lru_cache
from itertools import product
from math import gcd

from . import scanner


def _digits(x):
    if type(x) is not int or x < 0:
        raise ValueError("expected a natural input")
    return tuple(map(int, bin(x)[2:][::-1])) if x else ()


def _edge(scope, x, y):
    if scope == "positive":
        return x != 0
    if scope == "moving":
        return x != y
    raise ValueError("unknown clock scope")


def _end(dest, word):
    q = 0
    for b in word:
        q = dest[q+q+b]
    return q


@lru_cache(maxsize=None)
def _masks(n, g):
    # All output functions up to a global rotation, including disconnected
    # constraint graphs. One bit selects a complete assignment of residues.
    masks = [[0]*n for _ in range(n)]
    for i, tail in enumerate(product(range(g), repeat=n-1)):
        lab = (0, *tail)
        for a in range(n):
            for b in range(n):
                if (lab[b]-lab[a]) % g == 1:
                    masks[a][b] |= 1 << i
    return masks, (1 << (g**(n-1)))-1


def reject_smaller(rows, scope, g, n, seeds):
    """Every smaller machine embeds by adding unused states. Test all n^(2n)
    raw tables, including every state renaming, and all labels by bit masks.
    """
    if not 1 <= n <= 4 or not 2 <= g <= 6 or not seeds:
        raise ValueError("invalid obstruction")
    masks, full = _masks(n, g)
    examples = []
    for x in seeds:
        y = scanner.tick(rows, x)
        if not _edge(scope, x, y):
            raise ValueError("ineligible obstruction input")
        examples.append((_digits(x), _digits(y)))
    for dest in product(range(n), repeat=2*n):
        possible = full
        for u, v in examples:
            possible &= masks[_end(dest, u)][_end(dest, v)]
            if not possible:
                break
        if possible:
            raise ValueError(f"seed set permits a {n}-state clock on the examples")


def check_cycle(rows, scope, g, cycle):
    if not cycle or len(cycle) % g == 0:
        raise ValueError("cycle length does not exclude this modulus")
    for x, y in zip(cycle, cycle[1:]+cycle[:1]):
        if scanner.tick(rows, x) != y or not _edge(scope, x, y):
            raise ValueError("invalid or unguarded cycle edge")


def check_reader(rows, scope, g, reader):
    """A second all-input check. Compare the trimmed image by accumulating
    the output as a word ending at the last 1. Use the pending bit for
    equality and a separate zero-input check. Lean is the final referee.
    """
    dest, lab = reader["next"], reader["labels"]
    if (not 1 <= len(lab) <= 4 or len(dest) != 2*len(lab)
            or any(type(i) is not int or i not in range(len(lab)) for i in dest)
            or any(type(i) is not int or i not in range(g) for i in lab)):
        raise ValueError("malformed reader")
    def require(a, b):
        if (lab[b]-lab[a]) % g != 1:
            raise ValueError("incorrect reader on a completed word")
    image = scanner.tick(rows, 0)
    if _edge(scope, 0, image):
        require(0, _end(dest, _digits(image)))

    # Extend by one more input bit. A None pending bit means the first
    # emission is discarded. Finalize with a two-zero padding pass rather
    # than applying a specialized high-bit formula.
    def push(p, b, flush):
        q, a, t, r, prev, same = p
        next_q, out = rows[2*q+b]
        if not flush:
            a = dest[2*a+b]
        if prev is not None:
            same = same and prev == out
            t = dest[2*t+out]
            if out:
                r = t
        return next_q, a, t, r, b, same

    pending = [(0, 0, 0, 0, None, True)]
    seen = set()
    while pending:
        p = pending.pop()
        if p in seen:
            continue
        seen.add(p)
        if p[4] == 1:
            _, a, _, r, _, same = push(push(p, 0, True), 0, True)
            if scope == "positive" or not same:
                require(a, r)
        pending.extend(push(p, b, False) for b in (0, 1))
    return len(seen)-1


def check_evidence(report):
    counts = dict(readers=0, cycles=0, bounded=0)
    summaries = []
    for case in report["cases"]:
        rows = scanner.table(case["rows"])
        divisors = {"positive": 0, "moving": 0}
        for t in case["trials"]:
            scope, g, r = t["scope"], t["g"], t["reader"]
            if r is not None:
                if check_reader(rows, scope, g, r) != t["nodes"]:
                    raise ValueError("unmatched closure size")
                n = len(r["labels"])
                if n > 1:
                    reject_smaller(rows, scope, g, n-1, t["lower"])
                counts["readers"] += 1
            elif t["cycle"]:
                check_cycle(rows, scope, g, t["cycle"])
                divisors[scope] = gcd(divisors[scope], len(t["cycle"]))
                counts["cycles"] += 1
            else:
                reject_smaller(rows, scope, g, 4, t["seeds"])
                counts["bounded"] += 1
        summaries.append(dict(code=case["code"], cycle_gcd=divisors))
    return dict(counts=counts, cases=summaries)
