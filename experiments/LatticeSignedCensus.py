"""Exact negative census for the gaps below 149. No input files or packages.
Run python3 -B experiments/LatticeSignedCensus.py. See notes/lattice-signed-census.md.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def search(q, a, *, sweep=False):
    # Sweep: arbitrary length with e/L <= 7/19. Otherwise fix L=q, active=a.
    # At the rotated maximum the first active step has an odd maximum m.
    d = 3**a - 2**q
    check(d > 0 and (not sweep or (q, a) == (19, 12)), "wrong sign or sweep")
    top = 1
    while (3 * (top + 2) - 1)**a <= (top + 2)**a << q:
        top += 2
    # Only a fixed lap permits the lower bound from the closure sum.
    floor = 1 if sweep else (3**(a - 1) + d - 1) // d
    initial = [m**a for m in range(top + 1)]

    @lru_cache(maxsize=32768)
    def power(y):
        return y**a

    def eligible(m, y, shift):
        if shift >= 0:
            return power(y) <= initial[m] << shift
        return power(y) << -shift <= initial[m]

    stops, cycles, tried = Counter(), {}, set()

    def replay(start):
        # Replay from zero even for subsets which follow a different word.
        if start[-1] % 2 == 0:
            return "even maximum"
        state, seen, b = start, {start}, 0
        for t in range(1, (100000 if sweep else q) + 1):
            active = any(v % 2 for v in state)
            b += active
            if not sweep and (b > a or t - b > q - a):
                return "budget"
            factor = 3 if active else 1
            state = tuple(factor * v // 2 for v in state)
            if not eligible(start[-1], state[-1], q * b - a * t):
                return "height"
            if state == start:
                if sweep or t == q:
                    cycles[min(seen)] = (t, t - b)
                return "return"
            if state in seen:
                return "transient"
            seen.add(state)
        check(not sweep, "unresolved replay")
        return "no return"

    nodes = leaves = deepest = 0

    def visit(rows, t, b):
        nonlocal nodes, leaves, deepest
        nodes += 1
        check(nodes <= 869984930 and t < 500, "tree budget exceeded")
        deepest = max(t, deepest)
        if len(rows) <= (6 if sweep else 5) or (not sweep and t == q):
            leaves += 1
            if not sweep and t == q:
                rows = [r for r in rows if r[0] == r[1]]
            check(len(rows) <= 20, "unresolved terminal support")
            for k in range(1, len(rows) + 1):
                for subset in combinations(rows, k):
                    if not sweep:
                        if not subset[-1][2]:
                            continue
                        mask = 0
                        for r in subset:
                            mask |= r[3]
                        if mask != (1 << b) - 1:
                            continue
                    start = tuple(r[0] for r in subset)
                    if start not in tried:
                        tried.add(start)
                        stops[replay(start)] += 1
            return

        # Each row tracks initial and current magnitude, possible maximum,
        # and the active positions where this coordinate was odd.
        for active in (True, False):
            if not t and not active:
                continue
            nb = b + active
            if not sweep and (nb > a or t + 1 - nb > q - a):
                continue
            child = []
            last = covered = 0
            shift = q * nb - a * (t + 1)
            for m, x, can, mask in rows:
                if x % 2:
                    if not active or x < floor:
                        continue
                    mask |= 1 << b
                y = (3 * x if active else x) // 2
                can = can and (not active or eligible(m, y, shift))
                child.append((m, y, can, mask))
                if can:
                    last = len(child)
            del child[last:]
            for r in child:
                covered |= r[3]
            if child and covered == (1 << nb) - 1:
                visit(child, t + 1, nb)

    visit([(m, m, bool(m % 2), 0) for m in range(1, top + 1)], 0, 0)
    counts = Counter((t, e, len(s)) for s, (t, e) in cycles.items())
    print("sweep" if sweep else (q, a), "top", top, "floor", floor,
          "nodes", nodes, "leaves", leaves, "depth", deepest,
          "starts", len(tried), dict(stops), flush=True)
    print("counts (period, even, size)", dict(sorted(counts.items())), flush=True)
    if not sweep and q in (122, 141) and cycles:
        print("candidate cycles in magnitudes", cycles)
        raise RuntimeError("unexpected cycle, review required")
    return counts, len(tried)


if __name__ == "__main__":
    remaining = [(q, q-e) for q in range(1, 149) for e in range(q + 1)
                 if 19*e > 7*q and 3**(q-e) > 2**q]
    check(remaining == [(84, 53), (103, 65), (122, 77), (141, 89)], "split")
    short = {(19, 7, 2): 15, (19, 7, 3): 13, (19, 7, 4): 4, (19, 7, 5): 1}
    counts, n = search(19, 12, sweep=True)
    check(n == 73124 and counts == {**short, (1, 0, 1): 1, (3, 1, 1): 1,
          (3, 1, 2): 3, (3, 1, 3): 1, (11, 4, 1): 1, (11, 4, 2): 1}, "sweep")
    check(search(19, 12)[0] == short, "fixed-period control")
    for q, a in remaining[2:]:
        search(q, a)
