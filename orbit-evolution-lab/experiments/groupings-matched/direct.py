"""Targeted preimage refinements for the published GSSGGG comparison.

The input is the scanner and this one target. No search archive is read.
The reference reader's joint labels encode the current move and four suffix
predicates. Its role in the beam is to tell which suffixes are exact.
"""

from dataclasses import asdict, dataclass
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from oel.grouping_edits import _pairs
from oel.grouping_graph import admits
from oel.grouping_product import Product, certify, product
from oel.grouping_reader import Joint, Moore, bounded_normalize
from oel.grouping_search import CUTS, FLAT, LIMIT, digest, observation

CODE = 1494
WORD = (1, -2, -2, 1, 1, 1)
STATES = 1024
WIDTH = 16
ROUNDS = 16
BEAM_END = 15000
TOTAL = 20000
DIRECT = HERE / "direct"


def suffixes(graph, word):
    """layers[i] contains all vertices spelling word[i:] along *some* path."""
    moves = graph.joint.moves
    ways = [1] * len(moves)
    layers = [frozenset(range(len(moves)))]
    for m in reversed(word):
        prev = [0] * len(moves)
        for i, j in graph.edges:
            if moves[i] == m:
                prev[i] += ways[j]
        ways = prev
        layers.append(frozenset(i for i, count in enumerate(ways) if count))
    return tuple(reversed(layers)), sum(ways)


def proposals(graph, word, layers):
    """Refine each live source by suffix destinations or by individual edges."""
    live = layers[0]
    choices = set()
    out = [set() for _ in graph.joint.moves]
    for i, j in graph.edges:
        out[i].add(j)
    for target in layers[1:]:
        after = set()
        for i in live:
            good = out[i] & target
            after.update(good)
            if good and good != out[i]:
                choices.add((i, tuple(sorted(good))))
            if len(out[i]) > 1:
                choices.update((i, (j,)) for j in good)
        live = after
    yield from sorted(choices)


def split(graph, sources, destinations):
    """Split on the test x in sources and F(x) in destinations."""
    return Moore(0, graph.step, tuple(
        -1 if p is None else 2*p[0] + int(p[0] in sources and p[1] in destinations)
        for p in graph.pairs))


def merge(joint, i, j):
    return Moore(0, joint.step, tuple(
        -1 if v is None else i if v == j else v for v in joint.label))


def table_key(joint):
    return joint.step, tuple(-1 if x is None else x for x in joint.label), joint.moves


@dataclass
class Entry:
    attempt: int
    graph: Product
    layers: tuple
    paths: int

    @property
    def size_key(self):
        j = self.graph.joint
        return j.states, len(j.moves), table_key(j)


def agreement(entry, ref):
    """Longest proper suffix whose abstract starts equal its concrete starts."""
    steps, outputs = _pairs(entry.graph.joint, ref.graph.joint, LIMIT)
    compatible = {(a, b) for a, b, _ in outputs if a is not None}
    for i in range(1, len(entry.layers)-1):
        if all((a in entry.layers[i]) == (b in ref.layers[i]) for a, b in compatible):
            return len(entry.layers)-1-i, len(steps)
    raise ValueError("even the one-move predicate disagrees")


class Construction:
    def __init__(self, code, word):
        self.code, self.word = code, word
        self.obs = observation(code)
        self.log = []

    def offer(self, raw, kind, parent=None, operands=()):
        row = dict(at=len(self.log)+1, kind=kind, parent=parent, operands=operands)
        self.log.append(row)
        try:
            joint, peak = bounded_normalize(self.obs, raw, limit=LIMIT)
            row.update(states=joint.states, peak=peak, groups=len(joint.moves),
                       sha256=digest(asdict(joint)))
            if joint.states > STATES:
                row["status"] = "memory"
                return None
            g = product(self.code, joint, limit=LIMIT)
            row["peak"] = max(row["peak"], len(g.step))
            _, cuts = certify(self.code, joint, g.witnesses, limit=CUTS)
        except OverflowError as exc:
            row["status"] = "cuts" if str(exc) == "cut limit" else "intermediate"
            return None
        layers, paths = suffixes(g, self.word)
        if bool(paths) != admits(joint.moves, g.edges, self.word):
            raise ValueError("path count mismatch")
        row.update(status="admitted", paths=paths, cuts=len(cuts), edges=len(g.edges))
        return Entry(row["at"], g, layers, paths)

    def backward(self, base):
        """Recursively add all four predicates for the five-fact reader."""
        current = base
        for k in range(len(self.word)-2, 0, -1):
            g = current.graph
            src = {i for i, m in enumerate(g.joint.moves) if m == self.word[k]}
            raw = split(g, src, current.layers[k+1])
            current = self.offer(raw, "reference", current.attempt, (k,))
            if current is None:
                raise ValueError("reference construction exceeded budget")
        return current

    def beam(self, base, ref):
        if not base.paths:
            return [base]
        visited = {base.graph.joint}
        frontier = [base]
        for _ in range(ROUNDS):
            winners, children = [], []
            for parent in frontier:
                for i, js in proposals(parent.graph, self.word, parent.layers):
                    if len(self.log) >= BEAM_END:
                        return winners
                    raw = split(parent.graph, (i,), js)
                    child = self.offer(raw, "split", parent.attempt, (i, js))
                    if child is None:
                        continue
                    j = child.graph.joint
                    if j in visited:
                        self.log[-1]["status"] = "duplicate"
                        continue
                    visited.add(j)
                    if not child.paths:
                        winners.append(child)
                        continue
                    try:
                        length, size = agreement(child, ref)
                    except OverflowError:
                        self.log[-1]["status"] = "intersection-limit"
                        continue
                    row = self.log[-1]
                    row.update(exact=length, peak=max(row["peak"], size))
                    children.append(((-length, child.paths, j.states, table_key(j)), child))
            if winners or not children:
                return winners
            frontier = [c for _, c in sorted(children, key=lambda t: t[0])[:WIDTH]]
        return []

    def coarsen(self, start):
        winner = start
        while len(self.log) < TOTAL:
            j = winner.graph.joint
            keep = []
            for a, b in combinations(range(len(j.moves)), 2):
                if len(self.log) >= TOTAL:
                    break
                if j.moves[a] != j.moves[b]:
                    continue
                cand = self.offer(merge(j, a, b), "merge", winner.attempt, (a, b))
                if cand and not cand.paths:
                    keep.append(cand)
            if not keep:
                break
            winner = min(keep, key=lambda c: c.size_key)
        return winner

    def run(self):
        base = self.offer(FLAT, "move")
        if base is None:
            raise ValueError("base cost exceeded")
        ref = self.backward(base)
        if ref.paths:
            raise ValueError("target is realizable")
        wins = sorted(self.beam(base, ref), key=lambda c: c.size_key)
        starts = [ref, *wins[:8]]
        ends = [self.coarsen(start) for start in starts]
        lowest = min([*starts, *ends], key=lambda c: c.size_key)
        # Confirm that the exported reader has the smallest accepted cost seen.
        if lowest.graph.joint.states != min(r["states"] for r in self.log if r.get("paths") == 0):
            raise ValueError("missed smaller exclusion")
        def describe(c):
            trace = []
            index = c.attempt
            while index is not None:
                trace.append(index)
                index = self.log[index-1]["parent"]
            return dict(at=c.attempt, reader=asdict(c.graph.joint), lineage=trace[::-1])
        return dict(code=self.code, word=self.word, attempts=len(self.log), log=self.log,
                    beam_hits=[w.attempt for w in wins], reference=describe(ref),
                    coarsened=[[a.attempt, b.attempt] for a, b in zip(starts, ends)],
                    best=describe(lowest))


def _load(key, root):
    d = json.loads((Path(root) / "result.json").read_bytes())
    rec = d[key]
    reader = rec["reader"]
    row = d["log"][rec["at"]-1]
    j = Joint(tuple(map(tuple, reader["step"])), tuple(reader["label"]), tuple(reader["moves"]))
    if (d["code"] != CODE or tuple(d["word"]) != WORD or row["sha256"] != digest(asdict(j))
            or row["paths"] or row["states"] != j.states):
        raise ValueError("direct result mismatch")
    return j


def best(root=DIRECT):
    return _load("best", root)


def reference(root=DIRECT):
    return _load("reference", root)


if __name__ == "__main__":
    result = Construction(CODE, WORD).run()
    DIRECT.mkdir(exist_ok=True)
    with (DIRECT / "result.json").open("x") as f:
        json.dump(result, f, sort_keys=True, indent=2)
        f.write("\n")
    print(result["attempts"], "attempts. Reference", reference().states, "best", best().states)
