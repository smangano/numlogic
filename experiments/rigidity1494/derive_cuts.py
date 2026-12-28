"""Produce hints for replaying deterministic coloring exclusions in Lean.

Python 3.10+ and a C++17 compiler with unsigned __int128.  No SAT solver.
The default factors cover Claude's depth-15 list at 4b97b87. The 23
depth-16 factors supplied by sixteen.py cover the 149 words of 1b0afa8.
For the latter, remove the prefix through the last return to zero, then
use either a shared factor or the remaining word itself. Lean checks
both the individual derivations and coverage independently of the lists.

A proof is (steps, groups).  Each (i, j, n, proof) in steps forbids
giving i and j equal colors.  Its subproof may use all earlier exclusions
and assume equal colors at i+t and j+t for 0 <= t <= n, by determinism
through a shared n-letter word.  A group walks those assumed equalities.
The terminal groups exhibit either an internal conflict or a clique
of the target size (14 by default, 15 for the depth-16 proof).
"""

from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

from symbolic_cuts import raw_filter

# Contiguous factors, in the order used by the tree checker.
FACTORS = tuple(Path(__file__).with_name("blocks15.txt").read_text().splitlines())


def edges(word, run):
    """Reject a pair if either directed splice has no matching low ending."""
    f, b = run(word), run(word, True)
    assert all(f)
    return {(i, j) for i, j in combinations(range(len(f)), 2)
            if not (f[i] & b[j] and f[j] & b[i])}


def walk(group, links):
    """Order each equality class as a walk over literal assumptions."""
    path = [group[0]]
    todo = set(group[1:])
    while todo:
        queue = [[path[-1]]]
        seen = {path[-1]}
        for p in queue:
            if p[-1] in todo:
                break
            for dst in sorted(links.get(p[-1], set()) - seen):
                seen.add(dst)
                queue.append(p + [dst])
        else:
            raise ValueError("disconnected group")
        path.extend(p[1:])
        todo.remove(p[-1])
    return path


def size(proof):
    return 1 + sum(size(p) for i, j, n, p in proof[0])


def prune(word, proof, direct, target=14):
    """Trace dependencies backwards and retain only used exclusions."""

    def visit(node, available, links):
        steps, groups = node
        costs = available.copy()
        local = {}
        for i, j, n, subproof in steps:
            key = (i, j)
            if key in costs:
                continue
            assert 0 <= i < j and j + n <= len(word)
            assert word[i:i+n] == word[j:j+n]
            extended = {k: ends.copy() for k, ends in links.items()}
            for t in range(n + 1):
                extended.setdefault(i + t, set()).add(j + t)
                extended.setdefault(j + t, set()).add(i + t)
            short, deps = visit(subproof, costs, extended)
            local[key] = n, short, deps
            costs[key] = size(short) + sum(costs[d] for d in deps)

        assert len(groups) in (1, target)
        need = set()
        pairs = combinations(groups, 2) if len(groups) > 1 else [(groups[0], groups[0])]
        for left, right in pairs:
            options = {(min(a, b), max(a, b)) for a in left for b in right}
            used = min(options & costs.keys(),
                       key=lambda p: (0 if p in need else costs[p], p))
            if costs[used]:
                need.add(used)

        keep = []
        for key, (n, short, deps) in reversed(local.items()):
            if key in need:
                keep.append((*key, n, short))
                need.remove(key)
                need.update(deps)
        return (keep[::-1], [walk(g, links) for g in groups]), need

    result, missing = visit(proof, dict.fromkeys(direct, 0), {})
    assert not missing
    return result


def certificates(factors=FACTORS, *, run=None, target=14, edge_fn=None):
    """Return (factor, proof) pairs in order. Target is one plus the palette size."""
    factors = tuple(factors)
    if run is None and edge_fn is None:
        run = raw_filter(15)
    rows = []
    direct = {}
    for w in factors:
        assert 0 < len(w) < 127 and set(w) <= set("0123")
        direct[w] = edge_fn(w) if edge_fn else edges(w, run)
        data = " ".join(f"{x} {y}" for x, y in sorted(direct[w]))
        rows.append(f"{w} {len(direct[w])} {data}")

    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "derive_cuts"
        subprocess.run(["c++", "-O3", "-std=c++17", Path(__file__).with_suffix(".cpp"),
                        "-o", exe], check=True)
        output = subprocess.run([exe, str(target)], input="\n".join(rows), check=True, text=True,
                                stdout=subprocess.PIPE).stdout

    results = []
    for w, line in zip(factors, output.splitlines(), strict=True):
        proof = json.loads(line)
        if proof is None:
            raise ValueError(f"no derivation found for {w}")
        results.append((w, prune(w, proof, direct[w], target)))
    return results


if __name__ == "__main__":
    for index, (factor, derivation) in enumerate(certificates()):
        print(index, len(factor), size(derivation), factor)
