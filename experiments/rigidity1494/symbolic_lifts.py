"""Counterexample-guided SAT search for 1494 padded preimage certificates.

Requires python-sat. Count complete DFA states, including the dead residual.
A live graph accepts the prefix closure, with epsilon allowed. Every path
from its start must have a child path from the start, initially at bit zero,
with zero or more *projected* waits. Check that inclusion without a word cap.
"""

import argparse
from collections import deque
from itertools import combinations, product
from multiprocessing import get_context
from time import monotonic

from replay_lifts import project
from free_bit import scan

ALPH = range(4)
# (projected tag, child source parity) -> (child tag, child target parity)
TR = {
    (p, a): tuple(
        (2 * a + b, d)
        for b, d in product(range(2), repeat=2)
        if int(project(str(2 * a + b), d)) == p
    )
    for p in ALPH
    for a in range(2)
}


def advance(graph, states, p):
    return {(graph[q][t], d) for q, a in states for t, d in TR[p, a] if graph[q][t] >= 0}


def waiting(graph):
    states = {(0, 0)}
    while True:
        new = advance(graph, states, 0) - states
        if not new:
            return states
        states |= new


def failure(graph, factors=False):
    """Shortest uncovered walk, or None iff inclusion holds. -1 is dead."""
    nodes = range(len(graph))
    start = frozenset(product(nodes, range(2)) if factors else waiting(graph))
    todo = deque((q, start, ()) for q in (nodes if factors else [0]))
    seen = set()
    while todo:
        q, options, word = todo.popleft()
        if not options:
            return word
        if (q, options) in seen:
            continue
        seen.add((q, options))
        for p, dest in enumerate(graph[q]):
            if dest >= 0:
                todo.append((dest, frozenset(advance(graph, options, p)), word + (p,)))
    return None


def image(k):
    """Minimal complete DFA for factors with k unrestricted lifts.

    Determinize the k-fold product of the two-state lift relation.
    The only rejecting state is the empty subset. Start at state 0.
    """

    def steps(bits, p):
        if not bits:
            yield ()
        else:
            for t, d in TR[p, bits[0]]:
                for rest in steps(bits[1:], t):
                    yield (d,) + rest

    states = list(product(range(2), repeat=k))
    tab = {(s, p): list(steps(s, p)) for s in states for p in ALPH}
    sets = [frozenset(states)]
    ids = {sets[0]: 0}
    rows = []
    for subset in sets:
        row = []
        for p in ALPH:
            target = frozenset(t for s in subset for t in tab[s, p])
            if target not in ids:
                ids[target] = len(sets)
                sets.append(target)
            row.append(ids[target])
        rows.append(row)
    part = [int(not s) for s in sets]
    while True:
        classes = {}
        nxt = [
            classes.setdefault((b, *(part[j] for j in row)), len(classes))
            for b, row in zip(part, rows)
        ]
        if nxt == part:
            break
        part = nxt
    return [list(key[1:]) for key in classes], part[ids[frozenset()]]


class Search:
    def __init__(self, n, domain, solver):
        self.n, self.Q, self.solver = n, range(n), solver
        self.count = self.clauses = 0
        self.true = self.var()
        self.add(self.true)
        self.edge = {(q, p): self.vector(n) for q in self.Q for p in ALPH}
        # Live transitions are partial and deterministic. Number states by
        # first discovery in BFS (order 1,2,3,0). Every live state is reachable.
        seen = [self.true] + [-self.true] * (n - 1)
        for q in self.Q:
            self.add(seen[q])
            for p in (1, 2, 3, 0):
                row = self.edge[q, p]
                for x, y in combinations(row, 2):
                    self.add(-x, -y)
                for j in reversed(range(1, n)):
                    self.add(-row[j], seen[j - 1])
                    new = self.var()
                    self.add(-new, seen[j], row[j])
                    seen[j] = new
        self.add(*self.edge[0, 1])
        # Every factor can be lifted k times, with the boundary bits dropped.
        # Forward simulate each walk against the deterministic image DFA.
        trans, dead = domain
        pair = [self.vector(n) for _ in trans]
        for q in self.Q:
            self.add(pair[0][q])
            self.add(-pair[dead][q])
        for i, row in enumerate(trans):
            if i != dead:
                for p, j in enumerate(row):
                    for q in self.Q:
                        for dest, e in enumerate(self.edge[q, p]):
                            self.add(-pair[i][q], -e, pair[j][dest])
        # Exact padding reachability takes at most 2n-1 steps before w.
        # Underapproximating the available children is safe here, since we
        # require a concrete choice. Exact sets always satisfy these clauses.
        wait = [self.true] + [-self.true] * (2 * n - 1)
        for _ in range(2 * n - 1):
            wait = self.child(wait, 0, keep=True)
        self.parents, self.kids = {}, {}
        for factor in (True, False):
            self.parents[factor, ()] = [
                self.true if factor or q == 0 else -self.true for q in self.Q
            ]
            self.kids[factor, ()] = [self.true] * (2 * n) if factor else wait

    def var(self):
        self.count += 1
        return self.count

    def vector(self, n):
        return [self.var() for _ in range(n)]

    def add(self, *lits):
        self.solver.add_clause(lits)
        self.clauses += 1

    def child(self, prev, p, keep=False):
        """Justify every marked pair by a marked predecessor and a live edge."""
        layer = self.vector(2 * self.n)
        options = [[x] if keep else [] for x in prev]
        for i, old in enumerate(prev):
            q, a = divmod(i, 2)
            for t, d in TR[p, a]:
                for j, e in enumerate(self.edge[q, t]):
                    why = self.var()
                    self.add(-why, old)
                    self.add(-why, e)
                    options[2 * j + d].append(why)
        for x, reasons in zip(layer, options):
            self.add(-x, *reasons)
        return layer

    def require(self, word, factor):
        """If w is readable, so is a lift. Share the tests on common prefixes."""
        assert (factor, word) not in self.parents
        for i, p in enumerate(word):
            key = factor, word[: i + 1]
            if key in self.parents:
                continue
            before = factor, word[:i]
            row = self.parents[key] = self.vector(self.n)
            kids = self.kids[key] = self.child(self.kids[before], p)
            for q, old in enumerate(self.parents[before]):
                for j, e in enumerate(self.edge[q, p]):
                    self.add(-old, -e, row[j])
            for x in row:
                self.add(-x, *kids)

    def model(self):
        positive = {x for x in self.solver.get_model() if x > 0}
        return [
            [next((j for j, e in enumerate(self.edge[q, p]) if e in positive), -1) for p in ALPH]
            for q in self.Q
        ]


def controls():
    assert TR[1, 0] == () and TR[1, 1] == ((2, 1),)
    assert project("12", 1) == "01"
    # Reader of prefixes of 12. The child for 1 needs one projected wait.
    g = [[-1, 1, -1, -1], [-1, -1, 2, -1], [-1] * 4]
    assert not advance(g, {(0, 0)}, 1)
    assert advance(g, waiting(g), 1) == {(2, 1)}
    assert failure(g) == (1, 2)
    # Having a tag 2 edge can realize 1 from an extra bit of 1. It cannot
    # realize it from 0 if there is no leading wait transition.
    odd = [[-1, -1, 0, -1]]
    assert advance(odd, {(0, 1)}, 1) == {(0, 1)}
    assert not advance(odd, waiting(odd), 1)
    both = [[0] * 4]
    s = waiting(both)
    for p in (1, 3, 1):
        s = advance(both, s, p)
    assert not s
    assert failure(both) == (3, 1)
    assert failure([[0, -1, -1, -1]]) is None  # passes closure, misses base
    assert [len(image(k)[0]) for k in range(1, 7)] == [4, 7, 11, 17, 27, 44]
    for p, a, b, d in product(ALPH, range(2), range(2), range(2)):
        # Directly test the local projection against actual scans.
        y = 6 + p // 2
        assert ((2 * a + b, d) in TR[p, a]) == (
            scan(b, 2 * y + a) // 2 == 2 * (scan(p % 2, y) // 2) + d
        )


def run(args):
    from pysat.solvers import Solver

    start = monotonic()
    domain = image(args.depth)
    print(f"Depth {args.depth}, image states {len(domain[0])}.", flush=True)
    print("1 total state: impossible (base and dead residual after 31).")
    for n in range(1, args.max_states):
        with Solver(name=args.solver) as sat:
            s = Search(n, domain, sat)
            rounds = 0
            while True:
                if not sat.solve():
                    print(
                        f"{n + 1} states UNSAT, {rounds} candidates, {s.count} variables, "
                        f"{s.clauses} clauses, elapsed {monotonic() - start:.2f}s",
                        flush=True,
                    )
                    break
                graph = s.model()
                assert graph[0][1] >= 0
                bad = False
                for factor in (False, True):
                    w = failure(graph, factor)
                    if w is not None:
                        bad = True
                        s.require(w, factor)
                if not bad:
                    print("Closure verified, live prefix graph (epsilon allowed)", graph)
                    return
                rounds += 1
                if rounds % 100 == 0:
                    print(
                        f"{n + 1} states, {rounds} candidates, {s.count} vars, "
                        f"elapsed {monotonic() - start:.2f}s",
                        flush=True,
                    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=6, choices=range(1, 10))
    parser.add_argument("--max-states", type=int, default=8, choices=range(2, 9))
    parser.add_argument("--seconds", type=int, default=1200)
    parser.add_argument("--solver", default="cadical195")
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser.add_argument("--controls-only", action="store_true")
    args = parser.parse_args()
    controls()
    print("Scanner table and boundary controls passed.", flush=True)
    if args.controls_only:
        raise SystemExit(0)
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    # A solver call can block inside C. Keep the wall clock outside the solver.
    worker = get_context("spawn").Process(target=run, args=(args,))
    worker.start()
    try:
        worker.join(args.seconds)
        if worker.is_alive():
            print("Time limit. Only the completed sizes are decided.")
            raise SystemExit(124)
        if worker.exitcode:
            raise SystemExit(worker.exitcode)
    finally:
        if worker.is_alive():
            worker.terminate()
            worker.join()
