"""Harmless search/style warnings cannot mask a proof failure or earn credit."""
import os
import unittest

from oel import examiner as exam, examsearch as search


class Boundaries(unittest.TestCase):
    def test_diagnostic_formats_are_distinct(self):
        term = [0, [["const", "Bool.false", []]]]
        exam._graph([term], count=1)
        with self.assertRaises(exam.ExamError):
            exam._graph([term])
        with self.assertRaises(exam.ExamError):
            exam._graph([term, term], count=1)
        with self.assertRaises(exam.ExamError):
            exam._graph([[1, [["const", "Bool.false", []]]]], count=1)
        for bad in ("by sorry", "by native_decide", "by classical exact true", "#eval true"):
            with self.assertRaises(exam.ExamError):
                exam.screen_term("check", bad)

    def test_proof_filter_is_still_strict(self):
        for proof in ("by sorry", "by admit", "by native_decide", "axiom x : False"):
            with self.assertRaises(exam.ExamError):
                exam.proposal(dict(check="fun _ _ => true", proof=proof, obligations=[]))


@unittest.skipUnless(os.environ.get("OEL_EXAM_NATIVE") == "1", "requires OS sandbox and Lean")
class Native(unittest.TestCase):
    def test_spare_variable(self):
        # Exactly Claude's one-line modification. This is untrusted source.
        source = search.read_program(exam.HERE/"PriceSearch.lean")
        modified = source.replace(b"  let col :=", b"  let spare := 0\n  let col :=", 1)
        self.assertNotEqual(source, modified)
        expected = next(c["data"] for c in exam.load(exam.HERE/"report.json")["search"]["cases"]
                        if c["code"] == 11502)
        with search.engine() as runner:
            result = search.find(runner, modified, 11502)
            self.assertEqual(result, dict(code=11502, data=expected))
            with self.assertRaisesRegex(exam.ExamError, "unused variable"):
                runner.run([*exam.FLAGS, "Search.lean"], export="export.terms")
            with self.assertRaisesRegex(exam.ExamError, "Unknown identifier"):
                search.find(runner, b"def search := unknownSearchProgram", 11502)

    def test_rule_and_feedback(self):
        original = exam.load(exam.HERE/"erase.json")
        proof = original["proof"].replace("intro c d h x", "intro c d h x\n  let spare := 0")
        self.assertNotEqual(proof, original["proof"])
        with exam.library() as bank:
            with exam.admit(bank, dict(original, proof=proof)) as session:
                exam.apply(session, [exam.load(exam.HERE/"zero.json")])
            for key, value, detail in (
                    ("check", "fun c d => (true", "submission.check:1:"),
                    ("proof", "by\n  exact (", "submission.proof:2:"),
                    ("proof", "by\n  exact badProof", "submission.proof:2:.*Unknown identifier"),
                    ("proof", "by exact sorryAx _ false", "sorry|forbidden")):
                with self.subTest(field=key, value=value), self.assertRaisesRegex(
                        exam.ExamError, detail):
                    with exam.admit(bank, dict(original, **{key: value})):
                        self.fail("invalid rule passed")
