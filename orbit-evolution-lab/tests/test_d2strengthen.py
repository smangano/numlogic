"""Failure-guided and unguided repairs must answer the goal supplied."""
from copy import deepcopy
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import unittest

import d2
from oel import d2counterexamples as cx
from oel import d2audit, d2journal, d2lean, d2memory, d2proof
from oel import d2strengthen as repair
from oel.__main__ import read


def plan():
    return read(d2.EXAMPLES / "counterexample-plan.json")


def saved():
    return read(d2.EXAMPLES / "strengthening.json")


def law(left, right):
    f, x = cx._fold("left", left)
    g, y = cx._fold("right", right)
    return {"law": {"defs": [f, g], "body": ["le", x, y]}}


class Strengthening(unittest.TestCase):
    def test_project_slots_before_constructing_goals(self):
        expected = [p for p in cx.stream(plan()) if p["op"] == "le"]
        with patch.object(cx, "_fold", wraps=cx._fold) as build:
            actual = cx.stream(plan(), only="le")
            self.assertEqual(build.call_count, 2*len(actual))
        self.assertEqual(actual, expected)
        self.assertEqual(len(actual), 12)
        with self.assertRaises(ValueError):
            cx.stream(plan(), only="missing")
        self.assertEqual(repair.stronger("le"), ["eq", "lt"])
        self.assertEqual(repair.stronger("lt"), [])
        self.assertEqual(repair.stronger("eq"), [])

    def test_standalone_proof_under_no_access_to_stream(self):
        claim = read(d2.EXAMPLES / "weak-07.json")
        self.assertEqual(claim, cx.stream(plan())[6]["claim"])
        self.assertEqual(d2proof.propose(claim)["kind"], "open")
        original = deepcopy(claim)
        with patch.object(cx, "stream", side_effect=AssertionError), \
             patch.object(d2journal.Journal, "get", side_effect=AssertionError):
            row, source = repair.solve(claim)
        self.assertEqual(claim, original)
        self.assertEqual(source, (d2.EXAMPLES / "Strengthen07.lean").read_text())
        self.assertEqual(row["step"], {"before": [0, 0], "bit": False, "after": [1, 0]})
        self.assertEqual(row["selected"], "lt")
        self.assertIn("theorem obstruction", source)
        self.assertIn("Int.le_of_lt", source)
        with patch.object(repair, "broken_step", side_effect=AssertionError):
            baseline, _ = repair._search(claim, "enumerate")
        self.assertIsNone(baseline["step"])
        self.assertEqual(baseline["selected"], row["selected"])
        self.assertEqual(baseline["candidates"][0]["outcome"], "initial")
        self.assertEqual(row["candidates"][0]["outcome"], "state")

    def test_equality_is_a_real_alternative(self):
        # Starting equal, both sides negate the register. The weak order
        # alone can reverse on the next step, while equality is inductive.
        claim = law([0, -1, 0, 0], [0, -1, 0, 0])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "fresh.sqlite"
            row, source = repair.solve(claim, journal=path)
            with d2memory.Memory(path) as db:
                snapshot = db.snapshot()
            d2audit.verify(snapshot)
            first, hypothesis, conclusion = snapshot["events"]
            self.assertEqual(first["status"], "open")
            self.assertEqual(hypothesis["response"]["seq"], 1)
            self.assertTrue(hypothesis["response"]["passed"])
            self.assertEqual(conclusion["premises"], [2])
            self.assertEqual(conclusion["claim"], claim)
        self.assertEqual((row["status"], row["selected"]), ("proved", "eq"))
        self.assertIn("theorem obstruction", source)
        self.assertEqual(row["step"]["before"], [0, 1])

    def test_precedence_and_no_false_credit(self):
        direct = law([0, 1, 0, 0], [0, 1, 0, 0])
        false = law([0, 1, 1, 0], [1, 1, 0, 1])
        with patch.object(repair, "broken_step", side_effect=AssertionError):
            for claim, verdict in ((direct, "proved"), (false, "refuted")):
                row, _ = repair._search(claim, "guided")
                self.assertEqual(row["status"], verdict)
                self.assertEqual(row["candidates"], [])
        # Seven zeros are needed to falsify this ≤. No witness through
        # length six, and the proposed strict invariant also fails.
        difficult = law([0, 1, 1, 0], [6, 1, 0, 1])
        row, source = repair.solve(difficult)
        self.assertEqual(row["status"], "open")
        self.assertIsNone(source)
        self.assertIsNone(row["selected"])
        self.assertEqual(row["candidates"][-1]["outcome"], "not_inductive")
        with self.assertRaisesRegex(ValueError, "weak comparison"):
            repair.solve(cx.stream(plan())[0]["claim"])

    def test_affine_failure_state_for_any_signs(self):
        for a, b, c, d in product(range(-2, 3), repeat=4):
            branches = lambda x, y: (0, [(x, y, "")]*2)
            step = repair.broken_step(("le", branches(a, b), branches(c, d)))
            if step is None:
                self.assertTrue(a == c and c >= 0 and b <= d)
            else:
                u, v = step["before"]
                self.assertLessEqual(u, v)
                self.assertGreater(a*u+b, c*v+d)
                self.assertEqual(step["after"], [a*u+b, c*v+d])

    def test_tamper_or_failed_check(self):
        original = saved()
        for change in [dict(step=None), dict(selected="eq"), dict(seq=12), dict(candidates=[]),
                       dict(status="refuted"), dict(step=dict(before=[0, 0], bit=0, after=[1, 0]))]:
            report = deepcopy(original)
            row = next(r for r in report["arms"][0]["rows"] if r["step"] is not None)
            row.update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                repair.verify(plan(), report)
        with patch.object(d2lean, "_check_generated", side_effect=RuntimeError("no checker")):
            with self.assertRaisesRegex(RuntimeError, "no checker"):
                repair.run(plan())
        with patch.object(repair, "broken_step", return_value=dict(before=[0, 0], bit=False, after=[2, 0])):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                repair.solve(read(d2.EXAMPLES / "weak-07.json"))

    def test_replay_both_controls(self):
        report = saved()
        self.assertEqual(repair.verify(plan(), report)["mode"], "integrity")
        check = repair.verify(plan(), report, replay=True)
        self.assertEqual(check["proofs"], {"guided": 6, "enumerate": 6})
        for arm in report["arms"]:
            self.assertEqual(arm["summary"]["proved"], [7, 10, 13, 16, 21, 31])
            self.assertEqual(arm["summary"]["refuted"], [2, 11, 20, 22, 24, 27])
            self.assertEqual(arm["summary"]["open"], [])
            self.assertEqual(arm["summary"]["candidates"], 12)
            self.assertEqual(arm["summary"]["attempts"], 6)
