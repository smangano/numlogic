"""Exact syntax counts, independent of candidate measurements and proofs."""

import json
from math import comb
import unittest

from oel.counts import counts, enumerate_small


BITS = [
    ("B", ("b", 0), (), 1),
    ("B", ("b", 1), (), 1),
    ("B", ("xor",), ("B", "B"), 1),
]

RULES = BITS + [
    ("N", ("n", 0), (), 1),
    ("N", ("n", 2), (), 2),
    ("N", ("from",), ("B",), 1),
    ("B", ("zero",), ("N",), 2),
    ("N", ("if",), ("B", "N", "N"), 1),
    ("P", ("nb",), ("N", "B"), 1),
    ("P", ("bn",), ("B", "N"), 1),
    ("P", ("four",), ("N", "N", "B", "B"), 1),
    ("P", ("six",), ("B", "B", "B", "B", "B", "B"), 1),
    ("C", ("assert",), ("B", "P"), 2),
    ("C", ("hole",), ("missing",), 1),
]


class CountsTests(unittest.TestCase):
    def test_cross_check_by_explicit_enumeration(self):
        rows = counts(RULES, 8)
        self.assertEqual(set(rows), {"B", "N", "P", "C", "missing"})
        self.assertEqual(rows["missing"], [0] * 9)
        for typ, row in rows.items():
            self.assertEqual(len(row), 9)
            for n, expected in enumerate(row):
                with self.subTest(typ=typ, n=n):
                    trees = list(enumerate_small(RULES, typ, n))
                    self.assertEqual(len(trees), expected)
                    self.assertEqual(len(set(map(json.dumps, trees))), expected)
        self.assertEqual(counts(reversed(RULES), 8), rows)

    def test_ordered_syntax_and_independent_trees(self):
        trees = enumerate_small(BITS, "B", 3)
        first = next(trees)
        self.assertEqual(first, ["xor", ["b", 0], ["b", 0]])
        first[1][1] = 42
        self.assertEqual(list(trees), [
            ["xor", ["b", 0], ["b", 1]],
            ["xor", ["b", 1], ["b", 0]],
            ["xor", ["b", 1], ["b", 1]],
        ])
        self.assertEqual(list(enumerate_small(RULES, "N", 2)), [
            ["n", 2], ["from", ["b", 0]], ["from", ["b", 1]]])
        self.assertEqual(next(enumerate_small(BITS, "B", 63))[0], "xor")

    def test_exact_large_catalan_coefficients(self):
        # A full binary tree with k internal nodes has k+1 binary leaves.
        b = counts(BITS, 400)["B"]
        for k in range(200):
            self.assertEqual(b[2*k+1], (comb(2*k, k) // (k+1)) * 2**(k+1))
            self.assertEqual(b[2*k+2], 0)
        self.assertEqual(counts(BITS, 0), {"B": [0]})

    def test_positive_cost_and_unambiguous_heads(self):
        for price in [0, -1, False, True, 1.5]:
            with self.assertRaises(ValueError):
                counts([("N", ("n", 0), (), price)], 2)
        for bad in (BITS + BITS, [("N", (), (), 1)], [("N", ("i",), "N", 1)]):
            with self.assertRaises(ValueError):
                counts(bad, 3)
        with self.assertRaises(ValueError):
            list(enumerate_small(BITS, "B", -1))
        with self.assertRaises(ValueError):
            list(enumerate_small(BITS, "N", 1))


if __name__ == "__main__":
    unittest.main()
