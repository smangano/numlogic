"""Structural edit identity and the logic of bounded sweep results."""

import json
import unittest
from pathlib import Path
from unittest.mock import patch

from orbitlab import Rule, compare, describe_pair, replay_edit, rule_cost


class EditTests(unittest.TestCase):
    def test_serialized_replay_and_direction(self):
        for before, after, kind, path in [
            (0, 1, "literal", []),
            (["add", "x", 1], ["add", "x", 0], "literal", [2]),
            (["shr", "x", 4], ["shr", "x", 5], "shift_amount", [2]),
            (["shl", "x", 3], ["shr", "x", 3], "shift_direction", [0]),
            (["parity", ["xor", "x", 1], "x"], ["parity", ["or", "x", 1], "x"], "operator", [1, 0]),
        ]:
            with self.subTest(kind=kind, path=path):
                a, b = Rule("a", before), Rule("b", after)
                pair = json.loads(json.dumps(describe_pair(a, b), sort_keys=True))
                self.assertEqual(pair["format"], "orbit-lab.pair.v1")
                edit = pair["edit"]
                self.assertEqual((edit["kind"], edit["path"]), (kind, path))
                self.assertEqual(replay_edit(a, edit, b.name), b)
                reverse = describe_pair(Rule("other", after), a)
                for key in ("pair_id", "family_id"):
                    self.assertEqual(pair[key], reverse[key])
                self.assertEqual(reverse["edit"]["old_subtree"], edit["new_subtree"])

    def test_original_cost_counts_every_occurrence(self):
        leaf = ["shl", 0, 4]
        self.assertEqual(rule_cost(Rule("two copies", ["xor", leaf, leaf])),
                         {"operations": 3, "literals": 4, "literal_bits": 8})

    def test_incompatible_rules_and_modified_evidence(self):
        a = Rule("a", ["and", "x", 1])
        for expr in [a.expr, ["parity", "x", 1], ["and", "x", 3], ["or", "x", 0], "x"]:
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                describe_pair(a, Rule("b", expr))
        edit = describe_pair(a, Rule("b", ["xor", "x", 1]))["edit"]
        for key, value in [("path", [-1]), ("path", [False]), ("path", [1, 0]),
                           ("before", "or"), ("after", "or"), ("old_subtree", ["and", "x", True]),
                           ("new_subtree", ["xor", "x", 1.0])]:
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                replay_edit(a, {**edit, key: value}, "b")


class ComparisonTests(unittest.TestCase):
    def test_one_step_agreement_can_end_outside_the_seed_range(self):
        # Identical outputs on 0..3. The orbit from 3 immediately leaves that range.
        a, b = [Rule(str(k), ["parity", 4, ["shr", "x", k]]) for k in (2, 3)]
        small = compare(a, b, 4, 2, focus_seed=3)
        self.assertEqual(small["same_values_below"], 4)
        self.assertIsNone(small["first_different_input"])
        self.assertEqual(small["focus"]["parent"]["trace"]["states"], ["3", "4", "1"])
        self.assertEqual(small["focus"]["child"]["trace"]["states"], ["3", "4", "0"])
        larger = compare(b, a, 5, 2, small_cutoff=4)
        self.assertEqual((larger["same_values_below"], larger["first_different_input"]), (4, "4"))
        self.assertEqual(larger["outcome"], "both_pass")

    def test_agreement_includes_inputs_zero_and_one_and_respects_limits(self):
        for x, y, first in [(0, 1, 0), (["and", "x", 0], ["and", "x", 1], 1)]:
            r = compare(Rule("a", x), Rule("b", y), 3, 1)
            self.assertEqual((r["same_values_below"], r["first_different_input"]), (first, str(first)))
            self.assertEqual(r["parent"]["tested"], 1)
        a, b = [Rule(str(k), ["shr", "x", k]) for k in (2, 3)]
        r = compare(a, b, 8, 1, max_bits=2)
        self.assertEqual(r["same_values_below"], 4)
        self.assertIsNone(r["first_different_input"])
        with patch.object(Rule, "step", side_effect=AssertionError("unexpected step")):
            r = compare(a, b, 8, 0, max_steps=0)
        self.assertEqual(r["same_values_below"], 0)
        self.assertIsNone(r["first_different_input"])

    def test_step_guard_precedes_all_rule_evaluations(self):
        a, b = Rule("a", 0), Rule("b", 1)
        with patch.object(Rule, "step", side_effect=AssertionError("started a sweep")):
            for horizon in (None, 100):
                with self.assertRaisesRegex(ValueError, "horizon.*max_steps"):
                    compare(a, b, 5, 51, horizon=horizon, max_steps=50)
        self.assertEqual(compare(a, b, 5, 1, horizon=50, max_steps=50)["outcome"], "both_pass")

    def test_summary_limits_each_list_without_changing_any_decision(self):
        # Even seeds exceed the bit limit on tick 1. Odd seeds repeat.
        a, b = [Rule(str(k), ["parity", "x", ["shl", "x", k]]) for k in (4, 5)]
        options = dict(cutoff=16, deadline=2, max_bits=4, small_cutoff=3, focus_seed=13)
        full = compare(a, b, **options)
        compact = compare(a, b, evidence_limit=2, **options)
        self.assertEqual(compact["format"], "orbit-lab.comparison-summary.v1")
        self.assertEqual(compact["evidence_limit"], 2)
        for side in ("parent", "child"):
            summary = compact[side]
            self.assertEqual((summary["miss_count"], summary["unknown_count"], summary["tested"]), (7, 7, 14))
            self.assertEqual(summary["first_failure"], "3")
            self.assertIsNone(summary["minimum_failure"])
            self.assertEqual(summary, {**full[side], "misses": full[side]["misses"][:2],
                                       "unknowns": full[side]["unknowns"][:2]})
        for key in ("baseline", "hit", "outcome", "focus", "same_values_below", "first_different_input"):
            self.assertEqual(compact[key], full[key])
        for invalid in (0, -1, 1.0, True):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                compare(a, b, 4, 1, evidence_limit=invalid)

    def test_indistinguishable_small_orbits_opposite_labels(self):
        examples = Path(__file__).resolve().parents[1] / "examples"
        rules = [Rule.from_json((examples / f"shift-{n}.json").read_text(encoding="utf-8"))
                 for n in (1, 2, 3)]
        # All three agree on the entire closed set below 8, including zero.
        for seed in range(8):
            for rule in rules:
                self.assertEqual(rule.step(seed), seed >> 1)
                self.assertEqual(rule.trace(seed, 32), rules[0].trace(seed, 32))
        self.assertEqual([rule.step(8) for rule in rules], [6, 4, 12])
        first, second = [compare(a, b, 16, 32, small_cutoff=8) for a, b in zip(rules, rules[1:])]
        for report in (first, second):
            self.assertEqual(report["baseline"]["outcome"], "both_pass")
        self.assertEqual(first["pair"]["family_id"], second["pair"]["family_id"])
        self.assertNotEqual(first["pair"]["pair_id"], second["pair"]["pair_id"])
        self.assertEqual(first["outcome"], "both_pass")
        self.assertIs(first["hit"], False)
        self.assertEqual(second["outcome"], "one_pass")
        self.assertIs(second["hit"], True)
        self.assertEqual(second["child"]["minimum_failure"], "8")
        self.assertEqual(second["focus"]["child"]["trace"]["states"], ["8", "12", "14", "15", "15"])

    def test_earlier_unknown_blocks_minimum_and_eligibility(self):
        # Seed 2 breaches the bit limit. Seed 3 then proves failure by repetition.
        term = ["parity", "x", ["shl", "x", 3]]
        a, b = Rule("a", ["and", term, term]), Rule("b", ["xor", term, term])
        r = compare(a, b, 4, 2, max_bits=2, small_cutoff=3)
        self.assertEqual((r["parent"]["status"], r["child"]["status"]), ("fail", "pass"))
        self.assertEqual(r["outcome"], "one_pass")
        self.assertEqual(r["baseline"]["outcome"], "inconclusive")
        self.assertIsNone(r["hit"])
        self.assertEqual(r["parent"]["first_failure"], "3")
        self.assertIsNone(r["parent"]["minimum_failure"])
        self.assertIsNone(r["parent"]["minimum_width"])
        self.assertEqual(r["parent"]["unknowns"][0]["seed"], "2")
        self.assertEqual(r["focus"]["parent"]["seed"], "3")

    def test_later_unknown_leaves_minimum_intact(self):
        a = Rule("a", ["parity", ["shl", "x", 2], "x"])
        b = Rule("b", ["parity", ["shr", "x", 2], "x"])
        r = compare(a, b, 4, 2, max_bits=2, small_cutoff=3)
        self.assertEqual(r["outcome"], "both_fail")
        self.assertIs(r["hit"], False)
        self.assertEqual(r["parent"]["minimum_failure"], "2")
        self.assertEqual(r["parent"]["minimum_width"], 2)
        self.assertEqual(r["parent"]["unknowns"][0]["seed"], "3")

    def test_no_smaller_cutoff_no_hit_claim(self):
        a, b = Rule("a", 1), Rule("b", 2)
        r = compare(a, b, 4, 1)
        self.assertEqual(r["outcome"], "one_pass")
        self.assertIsNone(r["baseline"])
        self.assertIsNone(r["hit"])
        self.assertIs(compare(a, b, 4, 1, small_cutoff=3)["hit"], False)
