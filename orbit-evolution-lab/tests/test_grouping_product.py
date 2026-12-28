"""Run only the fixed, unrelated scanner controls."""

import unittest
from dataclasses import replace
from fractions import Fraction

from oel.coverage import Counterexample
from oel.grouping_product import certify, product
from oel.grouping_reader import Moore, normalize
from oel.grouping_validation import (ALTERNATE, CONTROLS, FLAT, HALVE, INCREMENT,
                                     evaluate, reference, report, validate)


class ProductTests(unittest.TestCase):
    def test_independent_oracles_and_memory(self):
        cases = list(validate())
        self.assertEqual([c for c, _, _ in cases], [HALVE, INCREMENT, ALTERNATE])
        for code, run, winner in cases:
            summary = report(code, run, winner)
            self.assertEqual(summary["fixed"] + summary["additional"], summary["total"])
            self.assertEqual(summary["attempts"], 16)
            if code == INCREMENT:
                self.assertEqual(run.archive[0].proof.rate, 1)
                self.assertEqual(winner.proof.rate, Fraction(1, 3))
                self.assertEqual(winner.proof.allowance, Fraction(5, 3))
            else:
                self.assertEqual((winner.proof.rate, winner.proof.allowance), (0, 0))

    def test_successor_split_and_trimming(self):
        for code in CONTROLS:
            g = evaluate(code).graph
            for i, j in g.edges:
                child = normalize(CONTROLS[code], g.split((i, j)))
                seen, inverse = {}, {}
                for x in [*range(256), 1 << 250, 2**300 - 1, 2**301 - 2]:
                    u = g.joint.vertex(x)
                    v = g.joint.vertex(reference(code, x))
                    expected = (u, (u, v) == (i, j))
                    actual = child.vertex(x)
                    self.assertEqual(seen.setdefault(expected, actual), actual)
                    self.assertEqual(inverse.setdefault(actual, expected), expected)

    def test_missing_and_extra_edges(self):
        g = evaluate(HALVE).graph
        for k in range(len(g.edges)):
            with self.assertRaises(Counterexample):
                certify(HALVE, g.joint, g.witnesses[:k] + g.witnesses[k+1:])
        with self.assertRaisesRegex(ValueError, "false edge"):
            certify(HALVE, g.joint, g.witnesses + ((0, 1, 0),))

    def test_one_sided_inequality_is_insufficient(self):
        g = evaluate(INCREMENT).graph
        # A more permissive label passes a mere upper-bound test.
        wrong = replace(g.joint, moves=(1, 1))
        with self.assertRaisesRegex(ValueError, "false move on a terminal pair"):
            certify(INCREMENT, wrong, g.witnesses)
        with self.assertRaisesRegex(ValueError, "false move on a short"):
            certify(INCREMENT, replace(g.joint, moves=(0, 0)), g.witnesses)

    def test_limits_fail_closed(self):
        with self.assertRaises(OverflowError):
            product(INCREMENT, normalize(CONTROLS[INCREMENT], FLAT), limit=1)
        zero = normalize(Moore(0, ((0, 0),), (0,)), FLAT)
        with self.assertRaisesRegex(ValueError, "unsupported disappearing"):
            certify(0, zero, ((0, 0, 0),))
