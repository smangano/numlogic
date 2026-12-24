"""Generate finite lower bounds for low-first countdown readers.

Run python3 -B experiments/CountdownWidth.py [--write].
The independent verifier uses the certificates, not this search order.
"""
import argparse
from functools import lru_cache
from heapq import nsmallest
import json
from pathlib import Path
import re
from time import monotonic

from SmallMachineCountdown import orbit, scanner, word

OUTPUT = Path(__file__).resolve().parents[1] / "results" / "countdown-width.json"
WIDTHS = (6, 8, 10, 12, 14, 16)
CAP = 256


def halfway(examples, i, forbidden, clock):
    """All 2^i possible values before #, at the same countdown i.

    Upper bounds here are colorings of this graph only, never bounds on
    the size of an inductive reader. The checker reconstructs the edges.
    """
    prefixes = [word(i, x) for x in range(1 << i)]
    endings = {}
    for x, p in enumerate(prefixes):
        for suffix in examples.get(p, ()):
            endings.setdefault(suffix, []).append(x)
    adj = [set() for _ in prefixes]
    for suffix, positives in endings.items():
        clock()
        negatives = [x for x, p in enumerate(prefixes) if forbidden(p + suffix)]
        for x in positives:
            adj[x].update(negatives)
        for x in negatives:
            adj[x].update(positives)

    def degree(x):
        return len(adj[x]), -x

    # A proper coloring gives a checkable ceiling on clique size.
    colors = {}
    blocked = [set() for _ in prefixes]
    remaining = set(range(len(prefixes)))
    while remaining:
        v = max(remaining, key=lambda x: (len(blocked[x]), degree(x)))
        remaining.remove(v)
        c = 0
        while c in blocked[v]:
            c += 1
        colors[v] = c
        for x in adj[v]:
            blocked[x].add(c)

    best = []
    for v in sorted(colors, key=degree, reverse=True):
        clock()
        clique = [v]
        common = adj[v].copy()
        while common:
            x = max(common, key=lambda y: (len(adj[y] & common), degree(y)))
            clique.append(x)
            common.intersection_update(adj[x])
        if len(clique) > len(best):
            best = clique
        if len(best) == max(colors.values()) + 1:
            break
    # If the bounds differ, try matching them. Fixing the clique's colors
    # breaks color symmetry. A failed heuristic never changes either bound.
    if len(best) < max(colors.values()) + 1:
        def larger(path, pool):
            clock()
            if len(path) > len(best):
                return path
            while len(path) + len(pool) > len(best):
                v = max(pool, key=degree)
                pool.remove(v)
                found = larger(path + [v], pool & adj[v])
                if found:
                    return found
            return None

        best = larger([], set(colors)) or best
        if len(best) < max(colors.values()) + 1:
            partial = {x: c for c, x in enumerate(best)}

            def complete():
                clock()
                if len(partial) == len(colors):
                    return True
                options = {x: set(range(len(best))) - {partial[y] for y in adj[x] if y in partial}
                           for x in colors if x not in partial}
                v = min(options, key=lambda x: (len(options[x]), -len(adj[x]), x))
                for c in sorted(options[v]):
                    partial[v] = c
                    if complete():
                        return True
                    del partial[v]
                return False

            if complete():
                colors = partial
    return dict(clique=best, coloring=[colors[x] for x in range(len(prefixes))])


def profile(code, slack):
    start = monotonic()
    tick = scanner(code)
    examples = {}
    best = {}
    snapshots = []

    def clock():
        if monotonic() - start >= 60:
            raise RuntimeError(f"{code}: time cap, inconclusive")

    @lru_cache(None)
    def entry(y):
        return orbit(tick, y)

    @lru_cache(None)
    def forbidden(w):
        lo, hi = w.split("#")
        if hi.endswith("0"):  # an illegal redundant high zero
            return False
        y = int((lo + hi)[::-1] or "0", 2)
        return entry(y)[0] > len(lo) + slack

    def distinguish(a, b):
        for yes, no in ((a, b), (b, a)):
            for ending, seed in examples[yes].items():
                if forbidden(no + ending):
                    return yes, seed
        return None

    def clique(name, candidates):
        # Each selected prefix only needs the positive seeds used by its
        # pairwise witnesses. The checker reconstructs their common endings.
        ordered = nsmallest(CAP, candidates, key=lambda p: (-len(examples[p]), len(p), p))
        chosen = {}
        for u in ordered:
            clock()
            edges = []
            for v in chosen:
                witness = distinguish(u, v)
                if witness is None:
                    break
                edges.append(witness)
            else:
                chosen[u] = set()
                for yes, seed in edges:
                    chosen[yes].add(seed)
        if len(chosen) > len(best.get(name, {})):
            best[name] = {p: sorted(seeds) for p, seeds in chosen.items()}

    for seed in range(1, 1 << WIDTHS[-1]):
        n = seed.bit_length()
        y = seed
        for i in range(n, -1, -1):
            w = word(i, y)
            for k in range(i+1, len(w)+1):
                examples.setdefault(w[:k], {}).setdefault(w[k:], seed)
            if i:
                y = tick(y)
        mu, d = entry(y)
        if mu > slack:
            print(code, "failed deadline", seed, n, y, mu, d, flush=True)
            return dict(code=code, slack=slack, snapshots=snapshots,
                        failure=dict(seed=seed, endpoint=y, extra=mu, period=d))
        if seed % 256 == 0:
            clock()
        if seed != (1 << n) - 1 or n not in WIDTHS:
            continue
        clique("terminal", (p for p in examples if p.startswith("#")))
        clique("marker", (p for p in examples if len(p) > 1 and p.endswith("#")))
        clique("live", (p for p in examples if not p.startswith("#")))
        clique("mixed", examples)
        # A clique in a restricted pool is still valid in a containing pool.
        for parent, child in (("live", "marker"), ("mixed", "live"), ("mixed", "terminal")):
            if len(best[parent]) < len(best[child]):
                best[parent] = best[child]
        half = halfway(examples, n//2, forbidden, clock)
        snapshots.append(dict(width=n, groups=best.copy(), half=half))
        print(code, n, *(len(g) for g in best.values()), f"{monotonic()-start:.2f}s", flush=True)
        print("halfway", len(half["clique"]), max(half["coloring"])+1, flush=True)
        clock()
    return dict(code=code, slack=slack, snapshots=snapshots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    print("code width terminal marker live mixed elapsed")
    data = [profile(code, slack) for code, slack in
            [(14252, 1), (9450, 1), (23649, 4), (13815, 3), (40374, 4)]]
    if args.write:
        # Keep each list of seed IDs or colors on one line.
        pretty = re.sub(r"\[\s*\d+(?:,\s*\d+)*\s*\]",
                        lambda m: json.dumps(json.loads(m[0])), json.dumps(data, indent=2))
        OUTPUT.write_text(pretty + "\n")
    elif json.loads(OUTPUT.read_text()) != data:
        raise SystemExit("Recomputed certificates differ")


if __name__ == "__main__":
    main()
