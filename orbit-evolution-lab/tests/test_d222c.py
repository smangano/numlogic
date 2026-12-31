"""D2.22c regression tests. Use anonymous implications and the seven public tables."""
import ast
import inspect
from itertools import combinations, product
import unittest
from unittest.mock import patch

from oel import d222ccolumns as col, d222clearn, d222csearch as search, d222tasks, scanner


CODES = (5022, 13814, 13820, 14247, 28935, 40338, 40554)


def failure_mask(path, n):
    """Direct tests of each bound, without any column or loss arithmetic."""
    return sum(1 << (3*i+d) for i, value in enumerate(path)
               for d in range(3) if value >= 2**(n+d))


def feasible(mask, examples):
    return all(not (mask & after) or mask & before for before, after in examples)


class AnonymousLearner(unittest.TestCase):
    def test_data_boundary(self):
        # The generic learner has no access to imports, files, scanner
        # identifiers, reference constants or search helpers.
        tree = ast.parse(inspect.getsource(d222clearn))
        nodes = list(ast.walk(tree))
        self.assertFalse(any(isinstance(n, (ast.Import, ast.ImportFrom)) for n in nodes))
        self.assertEqual([n.name for n in tree.body if isinstance(n, ast.FunctionDef)], ["choose"])
        self.assertEqual(list(inspect.signature(d222clearn.choose).parameters),
                         ["size", "anchor", "examples"])
        allowed = {"size", "anchor", "examples", "root", "mask", "old", "before",
                   "after", "selected", "smaller", "i", "close", "range"}
        for n in nodes:
            if isinstance(n, ast.Name):
                self.assertIn(n.id, allowed)
            if isinstance(n, ast.Call):
                self.assertIsInstance(n.func, ast.Name)
                self.assertIn(n.func.id, ("range", "close"))
            if isinstance(n, ast.Constant) and isinstance(n.value, int):
                self.assertIn(n.value, (0, 1))

    def test_all_small_implication_systems(self):
        # Every subset of the 16 possible two-column rows. Also test
        # pairs of three-column rows, where incomparable optima can occur.
        for size, length in ((2, 16), (3, 2)):
            masks = range(1 << size)
            rows = list(product(masks, repeat=2))
            for k in range(length+1):
                for examples in combinations(rows, k):
                    legal = [m for m in masks if feasible(m, examples)]
                    for anchor in range(size):
                        valid = [m for m in legal if m & (1 << anchor)]
                        result = d222clearn.choose(size, anchor, examples)
                        if not valid:
                            self.assertIsNone(result)
                        else:
                            self.assertIn(result, valid)
                            self.assertFalse(any(m != result and m & result == m for m in valid))

    def test_sparse_offset_and_full_conjunctions(self):
        # Require tests by implication, in reverse dependency order. None
        # of the non-anchor positions are intrinsically mandatory.
        for indices in ((0, 7, 11), (0, 3, 6, 9)):
            examples = [(1 << b, 1 << a) for a, b in zip(indices, indices[1:])][::-1]
            chosen = d222clearn.choose(12, 0, examples)
            self.assertEqual(search.terms(chosen), [list(divmod(j, 3)) for j in indices])
            self.assertIsNone(d222clearn.choose(12, 0, examples + [(0, 1 << indices[-1])]))

    def test_different_premises_may_cover_the_same_conclusion(self):
        # Neither premise alone suffices. Combining the two before
        # masks by projection would lose this correlation.
        a, b, c = 1 << 3, 1 << 6, 1 << 9
        layer = col.Layer(3, 2, {a | c: (0, 3), b | c: (1, 3)})
        self.assertIsNone(layer.counterexample(a | b, c))
        self.assertEqual(layer.counterexample(a, c), (1, 3))
        self.assertEqual(layer.counterexample(b, c), (0, 3))

    def test_sparse_and_consecutive_are_semantically_distinct(self):
        full = sum(1 << (3*i) for i in range(4))
        sparse = 1 | (1 << 7)
        # A failure at the omitted position, and another at the
        # retained position where the sparse rule allows one extra bit.
        for marks in (1 << 3, 1 << 6):
            layer = col.Layer(4, 1, {marks: (1, 4)})
            self.assertEqual(layer.counterexample(sparse, full), (1, 4))
            self.assertIsNone(layer.counterexample(full, sparse))
        layer = col.Layer(4, 1, {(1 << 6) | (1 << 7): (1, 4)})
        self.assertIsNone(layer.counterexample(sparse, full))


class Columns(unittest.TestCase):
    def test_padded_orbits_and_compressed_signatures(self):
        for code in CODES:
            table = scanner.table(d222tasks.rows(code))
            for layer in col.layers(table, 4):
                m = layer.depth
                memo = [{}, {}, {}]
                for n in range(m, 8):
                    for x in range(1 << n):
                        states = ()
                        for i in range(n):
                            states = col.advance(table, states, (x >> i) & 1, i < m)
                        expected = failure_mask(scanner.orbit(table, x, m), n)
                        self.assertEqual(col.signature(table, states, memo), expected)
                        self.assertEqual(col.comparisons(table, x, n, m), expected)
                        self.assertIn(expected, layer.signatures)
                # Representatives beyond this finite prefix must also be real.
                for marks, (x, n) in layer.signatures.items():
                    self.assertGreaterEqual(n, m)
                    self.assertLess(x, 1 << n)
                    self.assertEqual(marks, failure_mask(scanner.orbit(table, x, m), n))

    def test_column_limit_includes_successors(self):
        table = scanner.table(d222tasks.rows(5022))
        # At depth one, two initial states and a third under continuation.
        for cap in (1, 2):
            with self.assertRaises(col.Limit):
                next(col.layers(table, 1, limit=cap))
        layers = col.layers(table, 2, limit=3)
        self.assertEqual(next(layers).count, 3)
        with self.assertRaises(col.Limit):
            next(layers)

    def test_invalid_witness_fails_closed(self):
        table = scanner.table(d222tasks.rows(5022))
        bad = col.Layer(1, 1, {8: (0, 10)})
        with self.assertRaises(ArithmeticError):
            search.fail(table, bad, 1, 8)


class Teacher(unittest.TestCase):
    def test_trace_against_orbits(self):
        with patch.object(search, "DEPTH", 4):
            for code in CODES:
                rows = d222tasks.rows(code)
                table = scanner.table(rows)
                runs = search.experiment(rows)["runs"]
                self.assertEqual([r["seed"] for r in runs], [*search.SEEDS, 0])
                for r in runs:
                    self.assertEqual(r["status"], "exhausted")
                    self.assertEqual(len(r["trace"]), r["trials"])
                    history = []
                    for step in r["trace"]:
                        x, n, m = step["x"], step["n"], step["m"]
                        self.assertGreaterEqual(n, m)
                        self.assertLess(x, 1 << n)
                        path = scanner.orbit(table, x, m)
                        if r["seed"] == 0:
                            self.assertGreaterEqual(path[m], 1 << n)
                        else:
                            mask = search.select(table, m, r["seed"], history)
                            self.assertEqual(search.terms(mask), step["terms"])
                            self.assertIn([0, 0], step["terms"])
                            self.assertFalse(mask & failure_mask(path[:-1], n))
                            self.assertTrue(mask & failure_mask(path[1:], n))
                            self.assertNotIn((x, n), history)
                            history.append((x, n))

    def test_stale_examples_and_limits(self):
        table = scanner.table(d222tasks.rows(5022))
        for seed in search.SEEDS:
            with patch.object(col, "comparisons", side_effect=AssertionError("stale example used")):
                self.assertEqual(search.select(table, 3, seed, [(0, 1), (1, 2)]), 1)
            self.assertEqual(search.learn(table, seed, lambda m: None)["status"], "limit")
            with patch.object(search, "BUDGET", 1):
                cache = {1: next(col.layers(table, 1))}
                result = search.learn(table, seed, cache.get)
                self.assertEqual((result["status"], result["trials"]), ("limit", 1))
                self.assertFalse(result["solution"])
        self.assertEqual(search.direct(table, lambda m: None)["status"], "limit")
