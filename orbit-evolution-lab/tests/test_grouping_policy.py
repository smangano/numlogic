"""Synthetic forks, work limits and independent-review gate."""

import unittest
from fractions import Fraction

from oel.grouping_policy import beam, eligible


def run_tree(tree, *, sizes=None, order=None, calls=None, **limits):
    sizes, order = sizes or {}, order or {}

    def evaluate(parent, edit):
        if calls is not None:
            calls.append((parent, edit))
        return edit

    return beam("root", lambda node: tree.get(node, ()), evaluate,
                key=lambda node: (order.get(node, 0), node),
                states=lambda node: sizes.get(node, 1),
                identity=lambda node: node, **limits)


class BeamTests(unittest.TestCase):
    def test_greedy_misses_the_better_branch(self):
        tree = {"root": ("local", "detour"), "detour": ("winner",)}
        order = {"root": 5, "detour": 4, "local": 3, "winner": 1}
        greedy = run_tree(tree, width=1, order=order)
        wider = run_tree(tree, order=order)
        self.assertEqual(min(greedy.archive, key=order.get), "local")
        self.assertEqual(min(wider.archive, key=order.get), "winner")
        self.assertIn("detour", greedy.archive)  # pruned, still recorded
        self.assertEqual(wider.stop, "exhausted")

    def test_disjoint_bands_and_round_robin(self):
        sizes = {"a": 16, "b": 17, "c": 32, "d": 33, "e": 64, "f": 65}
        tree = {"root": tuple(reversed(sizes)), "a": ("x", "z"),
                "b": ("y",), "d": ("w",)}
        calls = []
        result = run_tree(tree, sizes=sizes, calls=calls, width=1)
        self.assertEqual(calls[6:], [("a", "x"), ("b", "y"), ("d", "w"), ("a", "z")])
        self.assertNotIn("f", result.archive)
        self.assertTrue({"c", "e"}.issubset(result.archive))
        self.assertEqual(result.attempts, 11)

    def test_distinct_global_identities_and_invalid_edits_use_attempts(self):
        tree = {"root": (None, "overflow", "a", "a", "root", "b"), "a": ("b",)}
        calls = []
        result = run_tree(tree, sizes={"overflow": 3}, bands=(1, 2), calls=calls,
                          max_attempts=6)
        self.assertEqual(result.archive, ("root", "a"))
        self.assertEqual((result.stop, result.attempts, len(calls)), ("attempts", 6, 5))
        self.assertEqual(run_tree(tree, max_attempts=1).archive, ("root",))

    def test_hidden_renaming_consumes_work(self):
        result = beam("R", lambda node: ("A", "a", "r") if node == "R" else (),
                      lambda parent, edit: edit, key=str, states=lambda node: 2,
                      identity=str.lower)
        self.assertEqual(result.archive, ("R", "A"))
        self.assertEqual(result.attempts, 4)

    def test_late_proposal_is_discarded(self):
        elapsed = 0

        def evaluate(parent, edit):
            nonlocal elapsed
            elapsed += edit
            return edit

        result = beam(0, lambda node: (1, 3, 4), evaluate, key=int,
                      states=lambda node: 1, identity=int,
                      clock=lambda: elapsed, cpu_seconds=3)
        self.assertEqual(result.stop, "cpu")
        self.assertEqual(result.attempts, 3)
        self.assertEqual(result.archive, (0, 1))
        self.assertEqual(elapsed, 4)

    def test_bad_limits(self):
        for settings in ({"width": 0}, {"cpu_seconds": 0}, {"max_attempts": 0},
                         {"bands": (3, 3)}, {"bands": ()}, {"bands": (5, 4)}):
            with self.assertRaises(ValueError):
                run_tree({}, **settings)


class ReviewTests(unittest.TestCase):
    def test_only_strict_rate_or_confirmed_word(self):
        direct = (Fraction(1, 3), Fraction(1, 2))
        self.assertTrue(eligible(Fraction(1, 4), direct, complete=True))
        self.assertFalse(eligible(Fraction(1, 3), direct, complete=True))
        self.assertFalse(eligible(Fraction(2, 5), direct, complete=True))
        for verified in (True, False):
            for clear in (True, False):
                self.assertEqual(eligible(Fraction(1, 2), direct, complete=True,
                                          witness_verified=verified, archive_clear=clear),
                                 verified and clear)

    def test_incomplete_results_are_ineligible_even_with_a_witness(self):
        one, zero = Fraction(1), Fraction(0)
        for complete, direct in ((False, (one, one)), (True, (one, None)),
                                 (True, (one,)), (True, (one, 1.0)), (True, None)):
            self.assertFalse(eligible(zero, direct, complete=complete,
                                      witness_verified=True, archive_clear=True))
