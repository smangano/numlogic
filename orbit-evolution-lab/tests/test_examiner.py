"""Soundness, protocol order, replay and budget regressions for the examiner."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from oel import examcalibration as cal, examcontrols, examiner as exam, scanner


class Boundary(unittest.TestCase):
    def test_duplicate_and_large_submissions(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'rule'
            path.write_text('{"a": 1, "a": 1}')
            for size, expected in ((65536, 'rejected'), (5, 'resource')):
                with self.assertRaises(exam.ExamError) as rejected:
                    exam.load(path, size)
                self.assertEqual(rejected.exception.status, expected)

    def test_evidence_never_opened_on_failure(self):
        for case in [dict(cal.FALSE, check="#eval 2"), dict(cal.FALSE, obligations=["needs proof"])]:
            with patch.object(exam, "load", return_value=case) as loader:
                out = exam.submission("rule", "missing")
                self.assertIn(out["status"], {"rejected", "debt"})
                self.assertFalse(out["credit"])
                if out["status"] == "debt":
                    self.assertEqual(out["obligations"], ["needs proof"])
                loader.assert_called_once_with("rule")
        with patch.object(exam, "library", side_effect=exam.ExamError("resource", "timeout")):
            result = exam.submission(exam.HERE/"price.json", "missing")
            self.assertEqual((result["stage"], result["status"], result["credit"]),
                             ("rule", "resource", False))

    def test_freeze_precedes_opening_evidence(self):
        with patch.object(exam, "library"), patch.object(exam, "admit") as confirm:
            confirm.return_value.__enter__.return_value = (None, 'a'*64)
            ans = exam.submission(exam.HERE/"price.json", "never-read.json", 'b'*64)
            self.assertEqual((ans["status"], ans["stage"], ans["credit"]),
                             ("rejected", "rule", False))
            self.assertIn("digest", ans["reason"])

    def test_no_code_in_finite_data(self):
        p = {"code": 315, "data": [[1]]}
        self.assertEqual(exam.evidence(p), (315, [[1]]))
        for bad in (dict(p, code=True), dict(p, code=999999), dict(p, proof="rfl"),
                    dict(p, data=[[False]]), dict(p, data=[[2**63]]),
                    dict(p, data=[["1]]\n#eval 3"]]), dict(p, data=[[0]*4097])):
            with self.assertRaises(exam.ExamError):
                exam.evidence(bad)

    def test_expression_data(self):
        a = [0, [["const", "Bool.false", []]]]
        self.assertEqual(json.loads(exam._graph([a, a])), [a, a])
        for bad in ([1, [["nat", 0]]], [0, [["app", 0, 0]]],
                    [0, [["var", True]]], [0, [["const", "foo", [-1]]]],
                    [0, [["eval", "string"]]], [0, [["proj", "f", 0, -1]]]):
            with self.assertRaises(exam.ExamError):
                exam._graph([bad, a])

    def test_public_coverage(self):
        report = exam.load(exam.HERE/"report.json")
        self.assertEqual(report["budget"], cal.BUDGET)
        self.assertEqual(report["public"], cal.public(report["rules"]))
        self.assertEqual(len(report["public"]), 30)
        self.assertEqual(len(report["controls"]), 8)
        self.assertEqual({c["status"] for c in report["controls"]}, {"rejected", "debt"})
        for rule in report["rules"]:
            bank = examcontrols.cases(rule["id"])
            self.assertEqual(rule["cases"], [
                dict(code=c["code"], status="proved", synthetic=c.get("synthetic", False),
                     rows=len(c["data"])) for c in bank])
            for case in bank:
                if case["code"] in (315, 27736):
                    p = exam.HERE / (str(case["code"]) + ".json")
                    self.assertEqual(exam.load(p), dict(code=case["code"], data=case["data"]))

    def test_combined_needs_both_indices(self):
        c, = examcontrols.cases("combined")
        _, dest, pay, end = c["data"][:4]
        def cost(n):
            total = q = 0
            while n:
                e = 2*q + n%2
                total += pay[e]
                q = dest[e]
                n //= 2
            return total + end[q]
        rows = scanner.table(exam.d222tasks.rows(c["code"]))
        self.assertEqual([cost(x) for x in scanner.orbit(rows, 0, 2)], [4, 3, 4])
        self.assertEqual([cost(x) for x in scanner.orbit(rows, 3, 2)], [2, 4, 3])

    def test_costs(self):
        self.assertEqual(cal.estimate(4), 3_136_000)
        self.assertEqual(cal.estimate(8), 6_272_000)
        self.assertEqual(cal.estimate(32), 25_088_000)
        for n in (0, -1, True, 33):
            with self.assertRaises(ValueError):
                cal.estimate(n)


@unittest.skipUnless(os.environ.get("OEL_EXAM_NATIVE") == "1", "requires OS sandbox and Lean")
class Native(unittest.TestCase):
    def test_open_rule_and_forged_exports(self):
        # This rule is an actual induction in the two submitted terms. No
        # pricing, trie, or other solver module is available to the proposer.
        with exam.library() as bank:
            self.assertFalse((bank/"ExamControls.olean").exists())
            with exam.admit(bank, exam.load(exam.HERE/"erase.json")) as session:
                real_check = exam.load(session[0]/"export.terms")[0]
                exam.apply(session, [exam.load(exam.HERE/"zero.json")])
                with self.assertRaisesRegex(exam.ExamError, "decide"):
                    exam.apply(session, [dict(code=315, data=[])])
            # Bypass source screening and the proposer entirely. The trusted
            # decoder must reject a forged graph even if it is well formed.
            for name in ("sorryAx", "Lean.trustCompiler", "True.intro"):
                graph = [real_check, [0, [["const", name, []]]]]
                (bank/"input.terms").write_bytes(exam._graph(graph))
                with self.assertRaises(exam.ExamError) as verdict:
                    exam._build(exam.Runner(bank), "Forged", exam.VERIFY)
                self.assertEqual(verdict.exception.status, "rejected")
