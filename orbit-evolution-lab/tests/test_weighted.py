"""The weighted referee gets data only, even in the negative tests."""

from copy import deepcopy
import unittest
from unittest.mock import patch

from oel import weighted, weighted_kernel


# Every word, including the empty one, produces 1. The cost can therefore
# increase at zero, even though every orbit repeats.
CONSTANT_ONE = ((1, 0), (1, 0), (2, 1), (2, 1), (2, 0), (2, 0))
WIDTH = dict(weights=[1], first=[], last=[], delay=0, gap=1, extra=0)


class WeightedTests(unittest.TestCase):
    def test_shortest_word_and_distinct_endpoint_charges(self):
        args = dict(WIDTH, weights=[1, 2, 3, 4], first=[10, 20, 30, 40],
                    last=[100, 200, 300, 400])
        self.assertEqual(weighted.score(args, 0), 200)
        # Low-first 101 visits states 3, 6, 5. Charge the first full window once.
        self.assertEqual(weighted.score(args, 5), 4 + 3 + 30 + 2 + 200)
        self.assertEqual(weighted.score(dict(args, first=[]), 5), 2 + 3 + 2 + 200)
        self.assertEqual(weighted.score(WIDTH, 1 << 4096), 4097)

    def test_reject_zero_weight_and_malformed_programs(self):
        for change in [dict(weights=[0]), dict(weights=[]), dict(weights=[True]),
                       dict(weights=[1, 1, 1]), dict(first=[0]), dict(last=[-1]),
                       dict(delay=-1), dict(gap=0), dict(extra=False), dict(source="")]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                weighted.validate(dict(WIDTH, **change))

    def test_reject_unsafe_evidence_before_compilation(self):
        valid = weighted.produce(CONSTANT_ONE, WIDTH)
        with patch.object(weighted_kernel, "replay") as replay:
            for change in [dict(nodes=[]), dict(lean="import Fake"), dict(small=1),
                           dict(nodes=[[[], [0], 1, 1, 0, True]]),
                           dict(nodes=[[[], [0], 1, 1, 0, "by sorry"]]),
                           dict(nodes=[[[], [3], 1, 1, 0, 1]])]:
                with self.subTest(change=change), self.assertRaises(ValueError):
                    weighted.check(CONSTANT_ONE, WIDTH, dict(valid, **change))
            replay.assert_not_called()

    def test_reject_unknown_axiom_and_unexpected_reports(self):
        with self.assertRaises(RuntimeError):
            weighted_kernel._audit("'repeats' depends on axioms: [sorryAx]\n"
                                   "'exceptions' does not depend on any axioms", False)
        with self.assertRaises(RuntimeError):
            weighted_kernel._audit("", True)

    def test_kernel_checks_credit_and_exception(self):
        evidence = weighted.produce(CONSTANT_ONE, WIDTH)
        self.assertIs(evidence["small"], False)
        damaged = deepcopy(evidence)
        damaged["nodes"][0][-1] += 1  # one unit more than startup pays
        with patch.object(weighted, "produce", side_effect=AssertionError):
            weighted.check(CONSTANT_ONE, WIDTH, evidence)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                weighted.check(CONSTANT_ONE, WIDTH, damaged)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                weighted.check(CONSTANT_ONE, WIDTH, dict(evidence, small=True))
