"""Synthetic D1 controls. No table contents or evaluations are needed."""

from collections import Counter
from hashlib import sha256
from itertools import groupby, islice, product
import json
import unittest

import syntax


def term_prices(scope):
    """Independent spelling and price table, including the tick boundaries."""
    words = {"0": 1, "1": 2, "2": 3}
    for lane in {"S": ["Ax"], "P": ["Ax", "Ay"], "T": ["Ax", "Bx"]}[scope]:
        table, var = lane
        for tick, price in enumerate((2, 4, 5, 5, 6, 6, 6)):
            if lane == "Bx" and tick == 0:
                continue
            suffix = table + str(tick) + var
            for obs in "vwplh":
                words[obs + suffix] = price
            words["+w" + suffix] = price + 2
    return words


class SyntaxTests(unittest.TestCase):
    def test_census_and_scheduler_through_cap(self):
        # A legal, correctly priced, duplicate-free subset with the full
        # product's cardinality must be the whole product at each level.
        binder = {"S": 2, "P": 3, "T": 3}
        one = [(0, -1), (1, -1)]
        bindings = {"S": one, "P": one, "T": [(0, 1)]}
        common = {"-": 0, "even": 2, "odd": 2, "wide": 4}
        guards = {"S": common, "T": common, "P": dict(common, width=3, tail=3)}
        terms = {s: term_prices(s) for s in binder}
        census = syntax.census(2)
        expected = Counter()
        for scope in binder:
            prices = terms[scope].values()
            for g, left, right in product(guards[scope].values(), prices, prices):
                price = binder[scope] + g + 1 + left + right
                if price <= 21:
                    expected[price, scope] += 3 * len(bindings[scope])
            self.assertEqual(census[scope], [expected[i, scope] for i in range(22)])
            by_cost = Counter(prices)
            self.assertEqual(census[scope + ".term"], [by_cost[i] for i in range(22)])

        actual = Counter()
        previous = 0
        for cost, group in groupby(syntax.generate(2, 41), key=lambda item: item[0]):
            self.assertGreater(cost, previous)
            previous = cost
            seen = set()
            for _, claim in group:
                scope, a, b, guard, op, left, right = claim
                self.assertIn((a, b), bindings[scope])
                self.assertIn(op, ("=", "<=", "<"))
                self.assertNotIn(claim, seen)
                seen.add(claim)
                self.assertEqual(cost, binder[scope] + guards[scope][guard] + 1
                                 + terms[scope][left] + terms[scope][right])
                actual[cost, scope] += 1
        self.assertEqual(actual, expected)

    def test_small_tree_check_and_binding_multiplicity(self):
        for n in (0, 1, 3, 7):
            json.dumps(syntax.validate(n))
        rows = syntax.census(7)
        self.assertEqual(rows["S"][5], 21)
        self.assertEqual(rows["P"][6], 21)
        self.assertEqual(rows["T"][6], 63)
        self.assertFalse(any(syntax.census(1)["T"]))
        self.assertEqual(list(syntax.generate(0, 7)), [])

    def test_frozen_order_and_rotations(self):
        stream = list(syntax.generate(3, 7, 9))
        data = json.dumps(stream, separators=(",", ":")).encode()
        self.assertEqual(sha256(data).hexdigest(),
                         "4a024672a3011b574da00e9869d57354cb439ded2d2591be96ef7032b8a32791")
        self.assertEqual(stream, list(islice(syntax.generate(3, 7), len(stream))))
        self.assertNotEqual(stream[:9], list(syntax.generate(3, 8, 5)))
        level = [claim for cost, claim in stream if cost == 6]
        scopes = [claim[0] for claim in level]
        self.assertEqual(set(scopes[:3]), set("SPT"))
        self.assertEqual(scopes[:27], scopes[:3] * 9)
        for scope in "SPT":
            ops = [claim[4] for claim in level if claim[0] == scope]
            self.assertEqual(set(ops[:3]), {"=", "<=", "<"})
            self.assertEqual(ops, ops[:3] * (len(ops) // 3))
        for op in ("=", "<=", "<"):
            pairs = [tuple("lit" if t.isdigit() else t[0] for t in claim[-2:])
                     for claim in level if claim[0] == "S" and claim[4] == op]
            self.assertEqual(len(set(pairs[:11])), 11)
            self.assertEqual(pairs[11:22], pairs[:11])

    def test_exclusions_count_guard_variables_and_positive_tables(self):
        self.assertEqual(syntax.discard(("S", 0, -1, "-", "=", "+wA0x", "2")),
                         "no_positive_tick")
        self.assertEqual(syntax.discard(("P", 1, -1, "odd", "<", "vA1x", "0")),
                         "missing_variable")
        self.assertEqual(syntax.discard(("T", 0, 1, "-", "<=", "vA0x", "+wB1x")),
                         "missing_table")
        for guard in ("width", "tail"):
            self.assertIsNone(syntax.discard(("P", 1, -1, guard, "=", "vA1x", "0")))
        for guard in ("even", "odd", "wide"):
            self.assertIsNone(syntax.discard(("P", 1, -1, guard, "<", "+wA4y", "1")))
        self.assertIsNone(syntax.discard(("P", 1, -1, "-", "<", "lA0x", "hA3y")))
        self.assertIsNone(syntax.discard(("T", 0, 1, "-", "<=", "+wB6x", "+wA1x")))

    def test_aliases_preserve_every_field_except_equality_order(self):
        for op in ("=", "<", "<="):
            forward = ("T", 0, 1, "wide", op, "+wB6x", "vA1x")
            reverse = (*forward[:5], "vA1x", "+wB6x")
            self.assertEqual(syntax.canonical(list(forward)), forward)
            self.assertEqual(syntax.canonical(reverse), forward if op == "=" else reverse)

    def test_out_of_grammar_limits(self):
        for bad in (-1, True, 0.5):
            with self.assertRaises(ValueError):
                syntax.census(bad)
        for cap in (-1, 22):
            with self.assertRaises(ValueError):
                next(syntax.generate(1, 1, cap))


if __name__ == "__main__":
    unittest.main()
