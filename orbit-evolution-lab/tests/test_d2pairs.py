"""Bounded memory advantage is distinct from proof dependencies."""
from copy import deepcopy
import unittest
from unittest.mock import patch

import d2
from oel import d2helpers, d2lean, d2pairs, d2screen
from oel.__main__ import read


def counts(case, cap):
    outcomes = [0]*4
    for pair in case["pairs"]:
        a, b = (pair[k]["first"] for k in ("with_memory", "without_memory"))
        won = a is not None and a <= cap
        control = b is not None and b <= cap
        outcomes[{(True, False): 0, (True, True): 1, (False, True): 2, (False, False): 3}
                 [won, control]] += 1
    return outcomes


class MatchedSearchTests(unittest.TestCase):
    def setUp(self):
        self.snap = read(d2.EXAMPLES / "memory.json")
        self.plan = read(d2.EXAMPLES / "pair-plan.json")
        self.report = read(d2.EXAMPLES / "comparison.json")

    def test_recompute_all_paired_outcomes_and_direct_proofs(self):
        report = d2pairs.compare(self.snap, self.plan)
        self.assertEqual(report, self.report)
        self.assertEqual(report["direct"], [5, 6, 7])
        self.assertEqual(report["fresh_count"], 132)
        positive, distraction = report["cases"]
        self.assertEqual(counts(positive, 8), [15, 1, 0, 0])
        self.assertEqual(counts(distraction, 15), [0, 2, 2, 12])
        for case in report["cases"]:
            self.assertEqual(counts(case, 133), [0, 16, 0, 0])
        for seeded, distracted in zip(positive["pairs"], distraction["pairs"]):
            self.assertEqual(seeded["seed"], distracted["seed"])
            self.assertEqual(seeded["without_memory"], distracted["without_memory"])
            self.assertEqual(seeded["with_memory"]["via"], "retained")
            first = distracted["without_memory"]["first"]
            self.assertEqual(distracted["with_memory"]["first"], first+1)
            self.assertEqual(distracted["with_memory"]["candidate"],
                             distracted["without_memory"]["candidate"])
            self.assertIn(seeded["with_memory"]["candidate"], report["checked"])

    def test_charge_slots_and_allow_rediscovery_of_the_exact_helper(self):
        pool = list(d2screen.candidates())
        key, imported = d2pairs._retained(self.snap, self.plan["helpers"][0])
        same = next(p for p in pool if d2helpers.analyze(p)[0]["id"] == key)
        target = self.plan["target"]
        fresh = [pool[0], same]
        self.assertIsNone(d2pairs.search(target, fresh, 1)[0]["first"])
        self.assertEqual(d2pairs.search(target, fresh, 1, imported)[0]["first"], 1)
        arm, _ = d2pairs.search(target, fresh, 2)
        self.assertEqual((arm["first"], arm["via"]), (2, "fresh"))
        self.assertIsNone(d2pairs.search(target, fresh, 2, pool[0])[0]["first"])
        self.assertEqual(d2pairs.search(target, fresh, 3, pool[0])[0]["first"], 3)
        self.assertEqual(fresh, [pool[0], same])

    def test_cap_limits_actual_search_and_unproved_is_not_a_refutation(self):
        # Seed zero needs fifteen fresh attempts. Give each arm just one.
        with patch.object(d2lean, "replay", wraps=d2lean.replay) as replay:
            result = d2pairs.compare(self.snap, dict(self.plan, seeds=[0], budget=1, direct=[]))
        self.assertEqual(counts(result["cases"][0], 1), [1, 0, 0, 0])
        self.assertEqual(counts(result["cases"][1], 1), [0, 0, 0, 1])
        self.assertEqual(len(result["checked"]), 1)
        replay.assert_called_once()
        negative = dict(rows=self.snap["events"][9]["claim"]["rows"], start=0)
        empty = d2pairs.compare(self.snap, dict(self.plan, seeds=[0], target=negative, direct=[]))
        self.assertEqual(empty["checked"], [])
        for case in empty["cases"]:
            self.assertEqual(counts(case, 133), [0, 0, 0, 1])

    def test_no_claim_or_verdict_access_in_the_matched_stream(self):
        source = self.snap["events"][9]
        _, imported = d2pairs._retained(self.snap, self.plan["helpers"][0])
        self.assertEqual(set(imported), {"defs", "body"})
        isolated = deepcopy(self.snap)
        isolated["events"][9] = {k: source[k] for k in ("helpers", "program")}
        self.assertEqual(d2pairs._retained(isolated, self.plan["helpers"][0])[1], imported)
        for change in (dict(budget=True), dict(budget=0), dict(budget=134),
                       dict(target=source["claim"]), dict(seeds=[1, 1]), dict(seeds=[False]),
                       dict(helpers=[{"seq": 1, "name": "double"}]),
                       dict(helpers=[{"seq": 30, "name": "advance"}]),
                       dict(helpers=[{"seq": 9, "name": "advance"}, self.plan["helpers"][0]]),
                       dict(direct=[4]), dict(direct=[5, 5])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                d2pairs.compare(self.snap, dict(self.plan, **change))

    def test_no_unaided_credit_for_nested_iterator_reference(self):
        event = deepcopy(self.snap["events"][5])
        program = event["program"]
        append = next(f for f in program["defs"] if f["name"] == "append")
        # Never evaluated, but removing zero here would leave malformed code.
        append["body"] = ["if", ["bool", True], append["body"],
                          ["fold", ["word", []], ["int", 0], "zero"]]
        self.assertIsNone(d2pairs._direct(event))

    def test_failed_proof_check_cancels_report(self):
        with patch.object(d2lean, "replay", return_value=("", ["refuted"])):
            with self.assertRaisesRegex(RuntimeError, "unverified"):
                d2pairs.compare(self.snap, dict(self.plan, seeds=[0], budget=1, direct=[]))
        with patch.object(d2lean, "replay", side_effect=RuntimeError("checker unavailable")):
            with self.assertRaisesRegex(RuntimeError, "unavailable"):
                d2pairs.compare(self.snap, dict(self.plan, seeds=[0], budget=1, direct=[]))
