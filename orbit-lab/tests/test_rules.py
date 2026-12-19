"""Rule grammar, one-step semantics and exact trace checks."""

import json
import unittest
from pathlib import Path

from orbitlab import Rule


EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def example(filename):
    return Rule.from_json((EXAMPLES / filename).read_text(encoding="utf-8"))


class RuleTests(unittest.TestCase):
    def test_original_trees_round_trip(self):
        for filename, edit in [("3729-a.json", "xor"), ("3729-b.json", "add")]:
            with self.subTest(filename=filename):
                doc = json.loads((EXAMPLES / filename).read_text(encoding="utf-8"))
                self.assertEqual(doc["expr"], [
                    "and", ["xor", ["add", "x", "x"], [edit, "x", "x"]],
                    ["xor", ["shl", "x", 6], ["add", "x", 7]],
                ])
                restored = json.loads(json.dumps(example(filename).to_dict()))
                self.assertEqual(restored, doc)

    def test_exact_orbits(self):
        a, b = example("3729-a.json"), example("3729-b.json")
        self.assertEqual(a.trace(504, 96), [504 << t for t in range(97)])
        self.assertEqual(b.trace(504, 3), [504, 0, 0, 0])
        self.assertEqual(a.trace(0, 0), [0])
        for n in range(512):
            self.assertEqual(a.step(n), (2 * n) & ((n << 6) ^ (n + 7)))
            self.assertEqual(b.step(n), 0)

    def test_shortcut_branch_order(self):
        shortcut = example("shortcut.json")
        self.assertEqual(shortcut.step(3), 5)
        self.assertEqual(shortcut.step(8), 4)
        self.assertEqual(shortcut.trace(1, 6), [1, 2, 1, 2, 1, 2, 1])
        self.assertEqual(shortcut.step(2**200 + 1), 3 * 2**199 + 2)

    def test_remaining_primitives(self):
        self.assertEqual(Rule("identity", "x").step(17), 17)
        self.assertEqual(Rule("zero", 0).trace(1, 2), [1, 0, 0])
        self.assertEqual(Rule("set low bit", ["or", "x", 1]).step(6), 7)
        self.assertEqual(Rule("shift", ["shl", "x", 1]).step(2**100), 2**101)
        self.assertEqual(Rule("shift", ["shr", 5, 0]).step(0), 5)
        # A nested parity test still reads the same input state.
        rule = Rule("nested", ["add", ["parity", 2, 1], ["parity", "x", 10]])
        self.assertEqual(rule.trace(3, 2), [3, 5, 7])
        self.assertEqual(rule.step(4), 11)

    def test_rule_envelope(self):
        for doc in [None, {}, [], {"format": "orbit-lab.rule.v2", "name": "x", "expr": 1},
                    {"format": "orbit-lab.rule.v1", "name": "x", "expr": 1, "extra": 2}]:
            with self.subTest(doc=doc), self.assertRaises(ValueError):
                Rule.from_json(json.dumps(doc))
        with self.assertRaises(ValueError):
            Rule.from_json('{"format":"orbit-lab.rule.v1","name":"x","expr":2,"expr":1}')
        for name in ("", "  ", None, 2):
            with self.subTest(name=name), self.assertRaises(ValueError):
                Rule(name, "x")

    def test_validate_both_branches_and_shift_amounts(self):
        for expr in [None, False, -1, 1.2, "1", "X", {}, [], ["add", "x"],
                     ["add", 1, 2, 3], [["xor"], 1, 1], ["mul", 2, 3],
                     ["shl", 1, -1], ["shr", "x", ["add", 1, 1]],
                     ["parity", "x", ["and", "x", True]]]:
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                Rule("bad", expr)

    def test_no_implicit_conversions(self):
        rule = Rule("identity", "x")
        for value in (True, False, -1, 0.0, "0", None):
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    rule.step(value)
                with self.assertRaises(ValueError):
                    rule.trace(value, 0)
                with self.assertRaises(ValueError):
                    rule.trace(1, value)
