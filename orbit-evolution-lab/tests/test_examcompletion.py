"""Public completion artifacts never enter the scored transcript."""
import os
import unittest
from unittest.mock import patch

from oel import examcompletion as comp, examiner


class Artifacts(unittest.TestCase):
    def test_answers_and_measurements(self):
        report = examiner.load(comp.HERE / "results.json")
        task, rows = comp.inputs()
        self.assertEqual(task, report["promptSHA256"])
        self.assertEqual(task, "d8d20fa582ade46054a2d6ca1e1ae34f81eecb5140624d0a82d3a8fb04fd5da7")
        self.assertEqual(report["promptFileSHA256"], comp.PROMPT)
        self.assertEqual((report["spent"], report["credit"]), (0, False))
        self.assertEqual([a["id"] for a in report["agents"]], list("ABC"))
        self.assertEqual([a["bytes"] for a in report["agents"]], [5387, 4812, 11675])
        for (info, obj), row in zip(rows, report["agents"]):
            self.assertEqual({k: row[k] for k in info}, info)
            self.assertEqual(obj["obligations"], [])
            if row["rule"] == "accepted":
                self.assertEqual(row["witness"], "verified")
                self.assertEqual(row["data"], comp._WITNESSES[info["id"]])
            else:
                self.assertIsNone(row["data"])
                self.assertEqual(row["witness"], "untested")


@unittest.skipUnless(os.getenv("OEL_EXAM_NATIVE") == "1", "requires isolated Lean")
class Replay(unittest.TestCase):
    def test_public_answers(self):
        with (patch.object(examiner.d222tasks, "check", side_effect=AssertionError("no tables")),
              patch("socket.socket", side_effect=AssertionError("no network"))):
            self.assertEqual(comp.replay(), examiner.load(comp.HERE / "results.json"))

    def test_bare_bank_exposes_promised_lemma_and_requires_a_witness(self):
        rule = examiner.load(examiner.HERE / "erase.json")
        # Compiling the source alone would miss a missing import in ExamBank.
        rule["proof"] = rule["proof"].replace("intro c d h x",
            "intro c d h x\n  have _max := SmallMachineBound.finite_max (fun i => run c x i) 0")
        with examiner.library() as bank, examiner.admit(bank, rule) as session:
            examiner.apply(session, [dict(code=0, data=[])])
            with self.assertRaises(examiner.ExamError) as miss:
                examiner.apply(session, [dict(code=27736, data=[])])
            self.assertEqual(miss.exception.status, "rejected")
