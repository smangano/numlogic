"""Rule grammar, one-step semantics and exact trace checks."""

import json
import unittest
from pathlib import Path

from orbitlab import Rule
from orbitlab.rules import MAX_DEPTH, MAX_SHIFT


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

    def test_shift_bound_applies_before_evaluation(self):
        self.assertEqual(Rule("wide", ["shl", "x", MAX_SHIFT]).step(1), 1 << MAX_SHIFT)
        for op in ("shl", "shr"):
            for amount in (MAX_SHIFT + 1, 10**11, 10**30):
                with self.subTest(op=op, amount=amount), self.assertRaisesRegex(ValueError, "shift amount"):
                    Rule("unused", ["parity", 0, [op, "x", amount]])

    def test_depth_boundary_and_decoder_overflow(self):
        expr = "x"
        for _ in range(MAX_DEPTH):
            expr = ["add", expr, 1]
        doc = {"format": "orbit-lab.rule.v1", "name": "nested", "expr": expr}
        rule = Rule.from_json(json.dumps(doc))
        self.assertEqual(rule.step(0), MAX_DEPTH)
        self.assertEqual(rule.to_dict(), doc)
        with self.assertRaisesRegex(ValueError, "depth"):
            Rule("too deep", ["parity", "x", expr])
        nested = '["add",' * 2000 + '"x"' + ',1]' * 2000
        with self.assertRaisesRegex(ValueError, "depth"):
            Rule.from_json('{"format":"orbit-lab.rule.v1","name":"nested","expr":' + nested + '}')

    def test_negative_zero_is_not_an_unsigned_literal(self):
        for expr in ("-0", '["shr","x",-0]'):
            with self.subTest(expr=expr), self.assertRaisesRegex(ValueError, "unsigned"):
                Rule.from_json('{"format":"orbit-lab.rule.v1","name":"bad","expr":' + expr + '}')

    def test_state_width_budget_includes_tick_zero(self):
        rule = example("3729-a.json")
        self.assertEqual(rule.trace(504, 1, max_bits=10), [504, 1008])
        self.assertEqual(rule.trace(0, 1, max_bits=1), [0, 0])
        with self.assertRaisesRegex(ValueError, "tick 0"):
            rule.trace(504, 0, max_bits=8)
        states = rule.iter_trace(504, 2, max_bits=10)
        self.assertEqual([next(states), next(states)], [504, 1008])
        with self.assertRaisesRegex(ValueError, "tick 2"):
            next(states)
        for limit in (True, 0, -1, 1.5):
            with self.subTest(limit=limit), self.assertRaises(ValueError):
                rule.trace(0, 0, max_bits=limit)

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
