"""Search for five compulsory cuts in 1494 with one free low bit.

At each height and filter depth, find one genuine word reaching the
height, then test its factors for avoidability on *any* such path.
The finite graph has no time bound. Python 3.10+, no solver required.
"""

from functools import cache
from itertools import combinations
from pathlib import Path

from free_bit import scan
from symbolic_lifts import image


@cache
def move(x, b):
    return scan(b, x) // 2


def walk(H, table, dead, pat=""):
    """Return either a reaching label word or a closed avoidance table.

    A state stores a row, a filter state and the length of a suffix equal
    to a prefix of pat. The empty pattern disables matching. Sinks and
    factor hits have no successor obligation in the avoidance table.
    """

    @cache
    def suffix(k, t):
        word = pat[:k] + str(t)
        return next(
            i for i in range(min(len(word), len(pat)), -1, -1) if word.endswith(pat[:i])
        )

    start = (0, 0, 0)
    queue = [start]
    index = {start: 0}
    pred = [None]
    cells = []
    for i, (x, q, k) in enumerate(queue):
        targets = [0, 0]
        for b in (0, 1):
            t = 2 * (x % 2) + b
            r = table[q][t]
            if r == dead:
                continue
            s = suffix(k, t)
            if pat and s == len(pat):
                continue
            y = move(x, b)
            if y >= H:
                letters = [str(t)]
                while i:
                    i, a = pred[i]
                    letters.append(str(a))
                return "".join(reversed(letters)), None
            nxt = (y, r, s)
            if nxt not in index:
                index[nxt] = len(queue)
                pred.append((i, t))
                queue.append(nxt)
            targets[b] = index[nxt]
        cells.append((x, q, k, *targets))
    return None, cells


def compulsory(H, table, dead):
    witness, _ = walk(H, table, dead)
    assert witness, "no genuine reaching word"
    forced = {}
    # Every compulsory factor occurs in this witness and has every
    # shorter substring compulsory. Avoiding a substring avoids the word.
    prev = {""}
    for size in range(1, len(witness) + 1):
        level = {witness[i : i + size] for i in range(len(witness) - size + 1)}
        prev = {p for p in level if p[1:] in prev and p[:-1] in prev}
        for p in sorted(prev):
            avoid, cells = walk(H, table, dead, p)
            if avoid is None:
                forced[p] = cells
            else:
                assert p not in avoid
                prev.remove(p)
        if not prev:
            break
    return witness, forced


def cuts(forced, table, dead):
    @cache
    def ok(w):
        q = 0
        for a in w:
            q = table[q][int(a)]
        return q != dead

    # A larger compulsory word preserves failures at the corresponding
    # cut since every factor of a passing word also passes.
    maximal = [p for p in forced if not any(p != f and p in f for f in forced)]
    vertices = [(p[:i], p[i:]) for p in sorted(maximal) for i in range(len(p) + 1)]
    adj = [set() for _ in vertices]
    for i, j in combinations(range(len(vertices)), 2):
        u, v = vertices[i]
        x, y = vertices[j]
        if not ok(u + y) or not ok(x + v):
            adj[i].add(j)
            adj[j].add(i)
    best = []

    def visit(pool, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        while len(chosen) + len(pool) > len(best) and len(best) < 5:
            i = max(pool, key=lambda a: (len(pool & adj[a]), -a))
            pool.remove(i)
            visit(pool & adj[i], chosen + [i])

    visit(set(range(len(vertices))), [])
    return [vertices[i] for i in best], maximal


def factors(w):
    return {w[i:j] for i in range(len(w)) for j in range(i + 1, len(w) + 1)}


def verify_ceiling(anchor, forced, table, dead):
    """Reconstruct the eleven witnesses and the hints in the Lean proof.

    To rule out any additional common factor, start with one passing word
    and remove candidates absent from other passing words. Only minimal
    noncompulsory pieces of the first word need an avoidance witness.
    """
    pool = factors(anchor) - forced.keys()
    minimal = {
        p
        for p in pool
        if (not p[:-1] or p[:-1] in forced) and (not p[1:] or p[1:] in forced)
    }
    alternatives = {walk(4096, table, dead, p)[0] for p in minimal}
    assert None not in alternatives
    others = []
    while pool:
        w = min(alternatives, key=lambda t: (len(pool & factors(t)), len(t), t))
        smaller = pool & factors(w)
        assert smaller < pool
        pool = smaller
        others.append(w)
    caps = [
        max([0] + [len(p) for p in forced if anchor[i:].startswith(p)])
        for i in range(len(anchor) + 1)
    ]

    def tags(s):
        return "[" + ",".join(map(str, s)) + "]"

    data = (
        "private def anchor : List Tag :=\n  "
        + tags(anchor)
        + "\n\nprivate def others : List (List Tag) :=\n  ["
        + ",\n   ".join(map(tags, others))
        + "]\n\nprivate def caps : List Nat :=\n  "
        + tags(caps)
    )
    path = (
        Path(__file__).resolve().parents[2]
        / "lean/SmallMachine1494SymbolicCeiling.lean"
    )
    assert data in path.read_text(), "Lean witnesses differ"
    print(
        f"Reproduced {len(others)+1} paths and {len(caps)} suffix bounds in {path.name}"
    )


def main():
    if not __debug__:
        raise SystemExit("Run without -O. The checks use assertions.")
    filters = {d: image(d) for d in (4, 5, 6)}
    print("height  depth  ticks  forced  maximal  clique")
    for h in range(5, 13):
        for d, (table, dead) in filters.items():
            witness, forced = compulsory(2**h, table, dead)
            solution, maximal = cuts(forced, table, dead)
            print(
                f"{2**h:6} {d:6} {len(witness):6} {len(forced):7} {len(maximal):8} {len(solution):7}"
            )
            if len(solution) == 5:
                print("Stopping at first five cuts:", solution)
                return
            assert len(solution) == 4
            assert set().union(*(factors(w) for w in maximal)) == forced.keys()
    print("Maximal words at height 4096, depth 6:", *maximal)
    verify_ceiling(witness, forced, table, dead)


if __name__ == "__main__":
    main()
