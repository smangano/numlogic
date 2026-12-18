"""Exact check of ABN Open Problem 1. See notes/lattice-2465.md.

Print one CSV row per possible maximum, in increasing order. Diagnostics
go to stderr. No depth, time or node cutoff is an accepted leaf.
"""

import argparse
import sys
from concurrent.futures import ProcessPoolExecutor


def maxima(q, p):
    """Odd maxima at a minimum of H, for the active fraction p/q."""
    if not (0 < p < q and 3**p < 2**q):
        raise ValueError("The bound needs a positive active fraction below log_3(2)")
    m = 1
    while (3*m + 1)**p >= m**p << q:
        m += 2
    return range(1, m, 2)


def replay(start, steps, active):
    """Direct iteration on the actual tuple at the start of a closed segment."""
    state = start
    count = 0
    for _ in range(steps):
        if any(x % 2 for x in state):
            count += 1
            state = tuple((3*x + x % 2) // 2 for x in state)
        else:
            state = tuple(x // 2 for x in state)
    if state != start or count != active:
        raise RuntimeError(f"Invalid repeat at {start} after {steps} ticks")


def explore(m, q, p, on_repeat=None):
    # An exhausted Python stack would fail the run, never prune a branch.
    sys.setrecursionlimit(10000)
    base = m**p
    path = [[] for _ in range(m + 1)]
    occurrences = {}
    nodes = depth = repeats = 0
    hits = []

    def visit(rows, t, a):
        nonlocal nodes, depth, repeats
        # Each row has the original label, its value, and one bit per A
        # recording whether this label could witness that decision.
        x = rows[-1][1]
        previous = occurrences.setdefault(x, [])
        for s, b in previous:
            if all(path[i][s] == v for i, v, _ in rows):
                repeats += 1
                state = tuple(v for _, v, _ in rows)
                replay(state, t - s, a - b)
                if on_repeat is not None:
                    on_repeat(state, t - s, a - b)
                if q * (a - b) == p * (t - s):
                    hits.append((s, t - s, state))
                return

        nodes += 1
        depth = max(depth, t)
        previous.append((t, a))
        for i, v, _ in rows:
            path[i].append(v)

        # E deletes odd labels. Check the entire prefix on the remaining
        # labels by taking the union of their witness bits.
        if x % 2 == 0:
            keep = []
            covered = 0
            for i, v, bits in rows:
                if v % 2 == 0:
                    keep.append((i, v // 2, bits))
                    covered |= bits
            if covered == (1 << a) - 1:
                visit(keep, t + 1, a)

        # A keeps all labels. Test H with exact powers, including equality.
        if any(v % 2 for _, v, _ in rows):
            y = x + (x + 1) // 2
            e = q * (a + 1) - p * (t + 1)
            if (y**p << max(0, -e)) >= (base << max(0, e)):
                nxt = [(i, v + (v + 1) // 2, (bits << 1) | (v % 2))
                       for i, v, bits in rows]
                visit(nxt, t + 1, a + 1)

        for i, _, _ in rows:
            path[i].pop()
        previous.pop()
        if not previous:
            del occurrences[x]

    visit([(i, i, 0) for i in range(1, m + 1)], 0, 0)
    return m, nodes, depth, repeats, hits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        # Check known ratios before the target. Reports can include several
        # rotations or different transients leading to the same cycle.
        for q, p, expected in ((5, 3, 1), (8, 5, 18), (46, 29, 14), (65, 41, 0)):
            roots = maxima(q, p)
            if q == 65 and roots != range(1, 1192, 2):
                raise RuntimeError("Unexpected range of maxima")
            tasks = [pool.submit(explore, m, q, p) for m in roots]
            results = [task.result() for task in tasks]
            hits = [(m, *hit) for m, _, _, _, found in results for hit in found]
            print(f"{q-p}/{q}: {len(roots)} roots, {len(hits)} reports,"
                  f" first {hits[:1]}", file=sys.stderr)
            if len(hits) != expected:
                raise RuntimeError(f"Unexpected cycles at {(q-p, q)}: {hits}")
            if q == 65:
                print("m,nodes,depth,repeats")
                for m, nodes, depth, repeats, _ in results:
                    print(m, nodes, depth, repeats, sep=",")
                print(f"Expanded {sum(r[1] for r in results)} nodes,"
                      f" replayed {sum(r[3] for r in results)} repeats,"
                      f" max expanded depth {max(r[2] for r in results)}",
                      file=sys.stderr)


if __name__ == "__main__":
    main()
