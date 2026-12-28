"""Untrusted one-tick certificate producer for lean/OELCoverage.lean.

Each row bounds output charges minus input charges below a cut. The checker
in Lean independently verifies starts, closure and canonical word endings.
No sampled transition or previous proof graph is an input to the product.
"""

from collections import deque
from dataclasses import dataclass

from .products import Counterexample
from .scanner import table, tick


@dataclass(frozen=True)
class Reader:
    """Low bit first. Index step and pay by state, then by the input bit."""
    root: int
    step: tuple
    pay: tuple
    finish: tuple
    label: tuple

    def __post_init__(self):
        n = len(self.step)
        if (not (len(self.pay) == len(self.finish) == len(self.label) == n)
                or any(len(row) != 2 for row in (*self.step, *self.pay))
                or type(self.root) is not int or self.root not in range(n)
                or any(type(i) is not int or i not in range(n) for row in self.step for i in row)
                or any(type(i) is not int or i < 0 for i in self.label)
                or any(type(i) is not int for row in (*self.pay, self.finish) for i in row)):
            raise ValueError("invalid reader")

    def read(self, x):
        """Return final state and signed height. Zero has no digits."""
        if type(x) is not int or x < 0:
            raise ValueError("expected a natural input")
        s, cost = self.root, 0
        while x:
            x, b = divmod(x, 2)
            cost += self.pay[s][b]
            s = self.step[s][b]
        return s, cost + self.finish[s]


class Unsupported(ValueError):
    """A finite credit table was unavailable. This does not refute the law."""


def _closure(rows, reader):
    # Keep a concrete low prefix attaining each best credit. Depth counts
    # the dropped wire too, so appending a high 1 makes a canonical input.
    best = {}
    queue = deque()

    def relax(key, credit, prefix, depth):
        if key in best and credit <= best[key][0]:
            return
        best[key] = credit, prefix, depth
        # Every prefix of this path was a strict improvement when enqueued.
        # Repeating a key on the path therefore witnesses a positive cycle.
        if depth > len(best):
            raise Unsupported("positive credit cycle, possibly outside the guard")
        queue.append(key)

    r = reader.root
    for b in (0, 1):
        for empty in (False, True):
            relax((rows[b][0], reader.step[r][b], r, empty), -reader.pay[r][b], b, 1)

    while queue:
        q, u, v, empty = key = queue.popleft()
        credit, prefix, depth = best[key]
        for b in (0, 1):
            state, a = rows[2*q+b]
            dest = v if empty else reader.step[v][a]
            gain = (0 if empty else reader.pay[v][a]) - reader.pay[u][b]
            # Empty means this output and the entire suffix consist of
            # padding. Internal zeroes must still advance the reader.
            for higher_empty in (False, True):
                if empty == (a == 0 and higher_empty):
                    relax((state, reader.step[u][b], dest, higher_empty),
                          credit + gain, prefix | (b << depth), depth + 1)
    return best


def produce(code, reader, guard, graph):
    """Return a guard witness and (q, u, v, empty, credit) rows.

    The guard is a set of final input states. The graph maps a pair of
    labels to an inclusive upper bound on the signed height change.
    Counterexample.x is a concrete input, including for a missing edge.
    """
    if type(code) is not int or code < 0:
        raise ValueError("expected a natural machine code")
    rows = table([list(divmod(code // 6**i % 6, 2)) for i in range(6)])
    guard = frozenset(guard)
    if any(type(i) is not int or i not in range(len(reader.step)) for i in guard):
        raise ValueError("invalid guard")
    for (u, v), bound in graph.items():
        if any(type(i) is not int or i < 0 for i in (u, v)) or type(bound) is not int:
            raise ValueError("invalid edge")

    best = _closure(rows, reader)
    # At each compatible terminal the maximum is attained by its retained
    # prefix followed by the last 1. Check these via an ordinary integer
    # tick. Incompatible guesses contribute harmless extra concrete words.
    words = {0, 1} | {lo | (1 << depth) for _, lo, depth in best.values()}
    witness = None
    for x in sorted(words):
        u, before = reader.read(x)
        if u in guard:
            if witness is None:
                witness = x
            v, after = reader.read(tick(rows, x))
            edge = reader.label[u], reader.label[v]
            if edge not in graph or after - before > graph[edge]:
                raise Counterexample(x)
    if witness is None:
        raise ValueError("empty guard on canonical words")
    return witness, tuple((*key, best[key][0]) for key in sorted(best))


def example_reader():
    """Recognize high-first 1110100 (label 1) and 1011 (label 2) for 1494."""
    # Track the longest suffix matching a prefix of either reversed pattern.
    patterns = ("0010111", "1101")
    states = sorted({p[:i] for p in patterns for i in range(len(p)+1)},
                    key=lambda s: (len(s), s))
    step = tuple(tuple(max(i for i, p in enumerate(states) if (s+b).endswith(p))
                       for b in "01") for s in states)
    labels = tuple(patterns.index(s)+1 if s in patterns else 0 for s in states)
    return Reader(0, step, ((1, 1),)*len(states), (0,)*len(states), labels)
