"""Paired rules from OrbitFeedbackAudit.sample(), generator 839ca97, seed 1219."""

import json
import unittest
from pathlib import Path
from unittest.mock import patch

from orbitlab import Descent, Rule, analyze, compare, describe_pair, replay_edit
from orbitlab.check_witness import _span
from orbitlab.historical_evidence import certifies_3533_blocks, certifies_3729_doubling, follow_up


def member(pair, side="A"):
    suffix = {"A": "-a" if pair == 3729 else "", "B": "-b"}[side]
    path = Path(__file__).resolve().parents[1] / "examples" / f"{pair}{suffix}.json"
    return Rule.from_json(path.read_text(encoding="utf-8"))


class ControlTests(unittest.TestCase):
    def test_original_one_edit_pairs(self):
        # A misses the historical 32-tick test at width 12. Either side can be the parent.
        for pair, path, old, new in [
            (3533, (1, 1, 0), "and", "add"),
            (3729, (1, 2, 0), "xor", "add"),
            (5638, (2, 1, 0), "or", "and"),
            (15043, (2, 2, 1, 2), 5, 6),
            (16813, (1, 1, 2, 0), "or", "and"),
        ]:
            with self.subTest(pair=pair):
                a, b = member(pair), member(pair, "B")
                self.assertEqual((a.name, b.name), (f"Pair {pair} A", f"Pair {pair} B"))
                edited = node = a.to_dict()["expr"]
                for index in path[:-1]:
                    node = node[index]
                self.assertEqual(node[path[-1]], old)
                node[path[-1]] = new
                self.assertEqual(edited, b.to_dict()["expr"])
                edit = describe_pair(a, b)["edit"]
                self.assertEqual(edit["path"], list(path))
                self.assertEqual(replay_edit(a, edit, b.name), b)

    def test_3729_doubling_certificate_requires_the_tree_and_all_three_bit_conditions(self):
        rule = member(3729)
        self.assertTrue(certifies_3729_doubling(rule, 504))
        self.assertTrue(certifies_3729_doubling(rule, 504 << 4000))
        self.assertFalse(certifies_3729_doubling(member(3729, "B"), 504))
        altered = rule.to_dict()["expr"]
        altered[2][1][2] = 5
        self.assertFalse(certifies_3729_doubling(Rule("changed shift", altered), 504))
        for seed, reason in [(0, "no growth"), (252, "carry into the block"),
                             (1016, "overlap after shifting"), (496, "uncovered top bit")]:
            with self.subTest(reason=reason):
                self.assertFalse(certifies_3729_doubling(rule, seed))

    def test_3729_citation_and_bit_limit_do_not_replace_the_certificate(self):
        rule = member(3729)
        fates, checked = follow_up(3729, rule, [504])
        self.assertEqual(checked["kind"], "growth")
        with patch("orbitlab.historical_evidence.certifies_3729_doubling", return_value=False):
            same_fates, unchecked = follow_up(3729, rule, [504])
        self.assertEqual(same_fates, fates)
        self.assertEqual(unchecked["first"], checked["first"])
        self.assertEqual(unchecked["observations"], {"bit_limit": 1})
        self.assertEqual(unchecked["kind"], "inconclusive")
        self.assertIsNone(unchecked["growth_argument"])

    def test_3729_late_bit_limit_preserves_confirmed_miss(self):
        r = compare(member(3729), member(3729, "B"), 512, 32,
                    small_cutoff=256, horizon=64, max_bits=41)
        self.assertIs(r["hit"], True)
        self.assertEqual(r["pair"]["costs"]["parent"],
                         {"operations": 7, "literals": 2, "literal_bits": 6})
        self.assertEqual(r["pair"]["edit"]["old_subtree"], ["xor", "x", "x"])
        self.assertEqual(r["pair"]["edit"]["new_subtree"], ["add", "x", "x"])
        miss, = r["parent"]["misses"]
        self.assertEqual((miss["seed"], miss["stop_reason"], miss["ticks"]), ("504", "bit_limit", 33))
        self.assertIsNone(miss["witness"])

    def test_15043_repetition_in_sweep(self):
        r = compare(member(15043), member(15043, "B"), 1467, 32, small_cutoff=256, horizon=64)
        self.assertIs(r["hit"], True)
        miss, = r["parent"]["misses"]
        self.assertEqual(miss["stop_reason"], "repetition")
        self.assertEqual(miss["witness"], {"kind": "repetition", "tick": 8,
                                           "value": "1466", "entry_tick": 0, "period": 8})

    def test_16813_sweep_keeps_the_other_witness(self):
        r = compare(member(16813), member(16813, "B"), 4096, 64,
                    small_cutoff=256, horizon=96, focus_seed=561)
        self.assertIs(r["hit"], True)
        focus = r["focus"]["parent"]
        self.assertEqual((focus["seed"], focus["answer"], focus["ticks"]), ("561", "yes", 33))
        self.assertEqual(r["parent"]["minimum_failure"], "4009")
        self.assertEqual([m["seed"] for m in r["parent"]["misses"]], ["4009", "4011", "4013", "4015"])
        fixture = Path(__file__).parent / "fixtures" / "16813-at-64.json"
        self.assertEqual(r["parent"]["misses"][0], json.loads(fixture.read_text(encoding="utf-8")))

    def test_16813_deadline_depends_on_seed(self):
        a, b = member(16813), member(16813, "B")
        for seed, answer, tick, value in [(561, "yes", 33, 166), (4009, "no", 78, 1447)]:
            with self.subTest(seed=seed):
                result = analyze(a.step, seed, deadline=64, horizon=96)
                self.assertEqual(result.answer, answer)
                self.assertEqual(result.witness, Descent(tick, value))
                self.assertEqual(analyze(b.step, seed, deadline=64).witness, Descent(1, 0))

    def test_15043_cycle(self):
        self.assertEqual(member(15043).trace(1466, 8), [
            1466, 2912, 5794, 11768, 23206, 47008, 92932, 187735, 1466,
        ])

    def test_5638_delayed_descent(self):
        rule = member(5638)
        # The edit changes the outer OR of 5 | (x | 3) to AND at expr[2][1][0].
        self.assertEqual(rule.to_dict()["expr"][2][1], ["or", 5, ["or", "x", 3]])
        states = rule.trace(1008, 86)
        self.assertTrue(all(n >= 1008 for n in states[1:86]))
        self.assertEqual(states[85:], [2286984185774087, 0])

    def test_3533_certificate_binds_tree_seed_and_locality(self):
        rule = member(3533)
        expr = rule.to_dict()["expr"]
        self.assertTrue(certifies_3533_blocks(rule, 1225))
        self.assertFalse(certifies_3533_blocks(rule, 19705))
        self.assertFalse(certifies_3533_blocks(member(3533, "B"), 1225))
        self.assertEqual(_span(expr[1]), (4, 7, 3))
        with self.assertRaises(ValueError):
            _span(member(3533, "B").to_dict()["expr"][1])  # addition can propagate carries
        expr[1][1][2][2] = 6
        self.assertFalse(certifies_3533_blocks(Rule("changed shift", expr), 1225))

    def test_3533_window_and_translated_high_bits(self):
        step = member(3533).step

        def pattern(m):
            return int("10011001" + "1" * m + "001", 2)

        for m in (0, 4, *range(8, 13)):
            self.assertEqual(step(pattern(m)), pattern(m + 4))
        # Short intermediate lengths need not work. They are never visited.
        self.assertNotEqual(step(pattern(1)), pattern(5))
        for extra in (1, 3, 4, 97):
            new = step(pattern(12 + extra))
            base = step(pattern(12))
            self.assertEqual(new & 127, base & 127)
            self.assertEqual((new >> 7) & ((1 << extra) - 1), (1 << extra) - 1)
            self.assertEqual(new >> (7 + extra), base >> 7)

    def test_3533_growing_block(self):
        rule = member(3533)
        self.assertEqual(rule.trace(1225, 3), [1225, 19705, 315385, 5046265])
        # The witness stays odd. Exercise the even branch and retain its zero term.
        self.assertEqual(rule.step(4), 5)
        self.assertEqual(rule.to_dict()["expr"][2], [
            "add", ["xor", ["and", "x", 5], 1], ["shr", ["shl", 4, 1], 7],
        ])
