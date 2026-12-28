"""Exact scores for finite, total graphs whose vertices carry signed moves.

A path earns the move of each vertex it *leaves*. Every vertex is a possible
start. These functions check facts about the graph. Connecting it to any
underlying machine requires a separate coverage and observation argument.
"""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Score:
    rate: Fraction
    allowance: Fraction
    potential: tuple[int, ...]
    cycle: tuple[int, ...]  # the closing edge goes back to the first entry


def _adjacency(moves, edges):
    if not moves or any(type(move) is not int for move in moves):
        raise ValueError("expected a nonempty sequence of integer moves")
    n = len(moves)
    out = [set() for _ in moves]
    for edge in edges:
        if (not isinstance(edge, (tuple, list)) or len(edge) != 2
                or any(type(v) is not int or not 0 <= v < n for v in edge)):
            raise ValueError("invalid edge")
        out[edge[0]].add(edge[1])
    if not all(out):
        raise ValueError("each vertex must have a successor")
    return tuple(tuple(sorted(row)) for row in out)


def _tight(out, gains, potential):
    return tuple(tuple(j for j in row if potential[i] == gains[i] + potential[j])
                 for i, row in enumerate(out))


def _cycle(tight):
    """Shortest maximizing cycle, breaking ties by least rotation.

    Each maximizing cycle uses only tight edges. Breadth-first search in
    sorted order finds the first shortest return to each root. Restrict to
    vertices no smaller than the root to represent each cycle canonically.
    """
    best = None
    for root in range(len(tight)):
        queue = deque([root])
        parent = {root: None}
        while queue:
            i = queue.popleft()
            if root in tight[i]:
                path = []
                while i is not None:
                    path.append(i)
                    i = parent[i]
                # Equal lengths at later roots cannot win the lexical tie.
                if best is None or len(path) < len(best):
                    best = tuple(reversed(path))
                break
            for j in tight[i]:
                if j > root and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if best == (root,):
            break
    if best is None:
        raise ValueError("no cycle attains the stated rate")
    return best


def score(moves, edges) -> Score:
    """Compute the graph's maximum cycle mean and sharp transient allowance."""
    out = _adjacency(moves, edges)
    n = len(moves)
    # Karp's formula, with paths starting at i and unrestricted endpoints.
    # Totality makes every length possible. Walks of length n must repeat a
    # vertex, so deleting a cycle gives an upper bound on the minimum slope.
    # Some start attains equality: prepend tight edges of a maximizing cycle
    # to an optimal adjusted path from that cycle until its length is n.
    walks = [(0,) * n]
    for _ in range(n):
        prev = walks[-1]
        walks.append(tuple(moves[i] + max(prev[j] for j in row)
                           for i, row in enumerate(out)))
    rate = max(min(Fraction(walks[n][i] - walks[k][i], n-k) for k in range(n))
               for i in range(n))
    a, b = rate.numerator, rate.denominator
    # After subtracting the rate, removing cycles cannot decrease gain.
    # Include the empty path so the least potential is nonnegative.
    p = tuple(max(b * walks[k][i] - a*k for k in range(n)) for i in range(n))
    gains = tuple(b * move - a for move in moves)
    cycle = _cycle(_tight(out, gains, p))
    return Score(rate, Fraction(max(p) - min(p), b), p, cycle)


def verify(moves, edges, score: Score) -> None:
    """Check a score without recomputing Karp's dynamic program.

    The inequalities upper-bound every adjusted path by its initial price.
    Tight paths to price zero attain those prices, and a tight cycle attains
    the rate. This rejects inflated allowances as well as unsafe bounds.
    """
    out = _adjacency(moves, edges)
    n = len(moves)
    if (not isinstance(score, Score) or type(score.rate) is not Fraction
            or type(score.allowance) is not Fraction):
        raise ValueError("expected exact rational scores")
    p = score.potential
    if (not isinstance(p, tuple) or len(p) != n
            or any(type(v) is not int or v < 0 for v in p)):
        raise ValueError("expected one nonnegative integer price per vertex")
    a, b = score.rate.numerator, score.rate.denominator
    gains = tuple(b * move - a for move in moves)
    if any(p[i] < gains[i] + p[j] for i, row in enumerate(out) for j in row):
        raise ValueError("potential inequality violated")
    tight = _tight(out, gains, p)
    if (not isinstance(score.cycle, tuple) or any(type(i) is not int for i in score.cycle)
            or score.cycle != _cycle(tight)):
        raise ValueError("wrong maximizing cycle")
    incoming = [[] for _ in moves]
    for i, row in enumerate(tight):
        for j in row:
            incoming[j].append(i)
    reached = {i for i in range(n) if p[i] == 0}
    queue = deque(reached)
    while queue:
        for i in incoming[queue.popleft()]:
            if i not in reached:
                reached.add(i)
                queue.append(i)
    if len(reached) != n:
        raise ValueError("potential is not minimal")
    if score.allowance != Fraction(max(p) - min(p), b):
        raise ValueError("incorrect transient allowance")


def admits(moves, edges, word) -> bool:
    """Can some path spell the entire word, using the same intermediate vertices?"""
    out = _adjacency(moves, edges)
    current = set(range(len(moves)))
    for move in word:
        if type(move) is not int:
            raise ValueError("expected integer move")
        current = {j for i in current if moves[i] == move for j in out[i]}
    return bool(current)
