"""Synthetic controls for exact graph scoring. No machine or orbit data."""

import unittest
from dataclasses import replace
from fractions import Fraction
from itertools import product

from oel.grouping_graph import Score, admits, score, verify


def exhaustive(moves, edges):
    """Independent oracle: list every simple path and every simple cycle."""
    n = len(moves)
    paths, cycles = [], []

    def visit(path):
        paths.append(path)
        for v in range(n):
            if (path[-1], v) in edges:
                if v == path[0]:
                    cycles.append(path)
                elif v not in path:
                    visit(path + (v,))

    for i in range(n):
        visit((i,))
    means = {c: Fraction(sum(moves[i] for i in c), len(c)) for c in cycles}
    rate = max(means.values())
    cycle = min((c for c in cycles if means[c] == rate), key=lambda c: (len(c), c))
    gains = [rate.denominator * x - rate.numerator for x in moves]
    p = [0] * n
    for path in paths:
        p[path[0]] = max(p[path[0]], sum(gains[v] for v in path[:-1]))
    return Score(rate, Fraction(max(p), rate.denominator), tuple(p), cycle)


class GroupingGraphTests(unittest.TestCase):
    def test_all_small_total_graphs(self):
        # All total directed graphs on one to three vertices, with loops
        # and arbitrary subsets of outgoing edges. Independently vary labels.
        for n in range(1, 4):
            for masks in product(range(1, 1 << n), repeat=n):
                edges = {(i, j) for i, mask in enumerate(masks)
                         for j in range(n) if mask & (1 << j)}
                for moves in product((-3, 2), repeat=n):
                    result = score(moves, iter(edges))
                    self.assertEqual(result, exhaustive(moves, edges), (moves, edges))
                    verify(moves, iter(edges), result)

    def test_rational_rate_and_transient(self):
        moves = (5, -2, 4, 0)
        edges = [(0, 1), (1, 0), (2, 0), (3, 3)]
        result = score(moves, edges)
        self.assertEqual(result, Score(Fraction(3, 2), Fraction(6), (7, 0, 12, 0), (0, 1)))
        verify(moves, edges, result)
        for bad in (replace(result, cycle=(1, 0)), replace(result, cycle=(2, 1)),
                    replace(result, allowance=Fraction(7)), replace(result, rate=1.5)):
            with self.assertRaises(ValueError):
                verify(moves, edges, bad)

    def test_false_bound_on_positive_cycle(self):
        # A zero loop really exists, but a disconnected cycle grows.
        moves = (0, 7, -3)
        edges = [(0, 0), (1, 2), (2, 1)]
        bad = Score(Fraction(0), Fraction(7), (0, 7, 0), (0,))
        with self.assertRaisesRegex(ValueError, "inequality"):
            verify(moves, edges, bad)

    def test_tight_cycle_is_not_enough(self):
        # Both loops are tight. The prices satisfy all inequalities but
        # the second component carries gratuitous extra credit.
        bad = Score(Fraction(0), Fraction(4), (0, 4), (0,))
        with self.assertRaisesRegex(ValueError, "not minimal"):
            verify((0, 0), [(0, 0), (1, 1)], bad)

    def test_tie_break_and_large_integers(self):
        moves = (10**30,) * 5
        edges = [(0, 3), (3, 0), (0, 2), (2, 0), (1, 4), (4, 1)]
        self.assertEqual(score(moves, reversed(edges)).cycle, (0, 2))
        self.assertEqual(score(moves, edges + [(4, 4)]).cycle, (4,))
        # Two near-equal rates must be distinguished exactly.
        self.assertEqual(score((10**30, 10**30 + 1), [(0, 0), (1, 1)]).cycle, (1,))

    def test_incompatible_paths(self):
        moves = (11, 20, 20, 31)
        edges = [(0, 1), (1, 1), (2, 3), (3, 3)]
        for word in ((), (11, 20), (20, 31), (11, 20, 20)):
            self.assertTrue(admits(moves, edges, word))
        self.assertFalse(admits(moves, edges, (11, 20, 31)))
        self.assertFalse(admits(moves, edges, (99,)))

    def test_malformed_graph(self):
        for moves, edges in (((), []), ((0,), []), ((1, 2), [(0, 1)]),
                             ((0,), [(0, -1)]), ((0,), [(0, 1)]), ((True,), [(0, 0)])):
            with self.assertRaises(ValueError):
                score(moves, edges)
