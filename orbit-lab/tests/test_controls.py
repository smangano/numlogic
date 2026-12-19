"""Witness rules from OrbitFeedbackAudit.sample(), generator 839ca97, seed 1219."""

import unittest
from pathlib import Path

from orbitlab import Rule


def witness(pair):
    path = Path(__file__).resolve().parents[1] / "examples" / f"{pair}.json"
    return Rule.from_json(path.read_text(encoding="utf-8"))


class ControlTests(unittest.TestCase):
    def test_15043_cycle(self):
        self.assertEqual(witness(15043).trace(1466, 8), [
            1466, 2912, 5794, 11768, 23206, 47008, 92932, 187735, 1466,
        ])

    def test_5638_delayed_descent(self):
        rule = witness(5638)
        # The original edit site disappears if 5 | (x | 3) is folded to 7 | x.
        self.assertEqual(rule.to_dict()["expr"][2][1], ["or", 5, ["or", "x", 3]])
        states = rule.trace(1008, 86)
        self.assertTrue(all(n >= 1008 for n in states[1:86]))
        self.assertEqual(states[85:], [2286984185774087, 0])

    def test_3533_growing_block(self):
        rule = witness(3533)
        self.assertEqual(rule.trace(1225, 3), [1225, 19705, 315385, 5046265])
        # The witness stays odd. Exercise the even branch and retain its zero term.
        self.assertEqual(rule.step(4), 5)
        self.assertEqual(rule.to_dict()["expr"][2], [
            "add", ["xor", ["and", "x", 5], 1], ["shr", ["shl", 4, 1], 7],
        ])
