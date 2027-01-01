"""Regression tests for the offline finder and the proposed paired trial."""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import examcalibration as cal, examiner as exam, examprompts, examsearch as search


class Protocol(unittest.TestCase):
    def test_schedule(self):
        plan = cal.plan()
        b = plan["budget"]
        self.assertEqual((b["spent"], plan["approvedPairs"]), (0, 0))
        self.assertEqual(b["inputTokens"], b["ruleInput"] * b["ruleTurns"] + b["searchInput"] * b["searchTurns"])
        self.assertEqual(b["outputTokens"], b["ruleOutput"] + b["searchOutput"])
        self.assertEqual((b["ruleTurns"], b["searchTurns"], b["calls"]), (4, 2, 6))
        self.assertEqual(b["ruleOutput"], 24000)
        pairs = plan["pairs"]
        self.assertEqual([p["pair"] for p in pairs], list(range(1, 33)))
        self.assertEqual([p["stage"] for p in pairs],
                         ["pilot"]*4 + ["intermediate"]*4 + ["main"]*24)
        for p in pairs:
            self.assertEqual(p["cumulativeMicros"], 896000*p["pair"])
        for group, panel in ((pairs[:4], [0]), (pairs[4:8], list(search.INTERMEDIATE))):
            self.assertEqual([p["tables"] for p in group], [panel]*4)
            self.assertEqual(Counter(p["first"] for p in group), dict(feedback=2, retry=2))
        for i, family in enumerate(search.FAMILIES, 1):
            group = pairs[8*i:8*i+8]
            self.assertEqual([p["tables"][0] for p in group], list(family)*4)
            for code in family:
                self.assertEqual(Counter(p["first"] for p in group if p["tables"] == [code]),
                                 dict(feedback=2, retry=2))

    def test_panel_is_covered(self):
        report = exam.load(exam.HERE/"report.json")
        self.assertEqual(report["version"], 3)
        missing = {r["code"] for r in report["public"] if "proved" not in r.values()}
        self.assertEqual(missing, {5022, 28935, 13814, 40338, 13820, 40554})
        self.assertEqual(missing, {c for f in search.FAMILIES for c in f})
        found = report["search"]
        self.assertEqual(found["negative"], "rejected")
        self.assertEqual(found["ruleDigest"], search.CLAUDE_DIGEST)
        self.assertEqual(found["programDigest"],
                         sha256((exam.HERE/"PriceSearch.lean").read_bytes()).hexdigest())
        self.assertEqual([r["code"] for r in found["cases"]], list(search.INTERMEDIATE))
        self.assertEqual(len(set(search.INTERMEDIATE)), 13)
        for r in found["cases"]:
            self.assertEqual(r["status"], "proved")
            exam.evidence(dict(code=r["code"], data=r["data"]))
            self.assertEqual(list(map(len, r["data"])), [6, 6, 3, 27])
            self.assertNotIn(r["code"], missing)

    def test_bare_screen_has_no_fixture_exception(self):
        with (patch.object(exam, "library") as lib, patch.object(exam, "admit") as admit):
            admit.return_value.__enter__.return_value = (None, 'a'*64)
            result = exam.submission(exam.HERE/"price.json", bare=True)
            self.assertEqual(result["status"], "accepted")  # simulated prover
            lib.assert_called_once_with(False)

    def test_smoke_only_uses_zero_and_does_not_apply_the_rule(self):
        with patch.object(search, "engine") as engine, patch.object(search, "find") as find, \
                patch.object(exam, "apply") as apply:
            runner = engine.return_value.__enter__.return_value
            for verdict in (dict(code=0, data=[]), exam.ExamError("miss", "no witness")):
                find.side_effect = [verdict]
                self.assertIsNone(search.smoke(b"program"))
                find.assert_called_with(runner, b"program", 0)
            apply.assert_not_called()
            find.side_effect = exam.ExamError("unavailable", "compiler gone")
            with self.assertRaisesRegex(exam.ExamError, "compiler gone"):
                search.smoke(b"program")

    def test_smoke_does_not_return_wrapper_output(self):
        source = b"test\nbad"
        err = exam.ExamError("rejected", "private stdout\nSearch.lean:4:12: error: missing\n"
                             "Search.lean:6:1: error: wrapper\n  evidence values")
        self.assertEqual(search._diagnosis(source, err),
                         "submission.finder:2:12: error: missing")

    def test_finder_type_errors_reach_repair_without_other_diagnostics(self):
        err = exam.ExamError("rejected", (
            "private stdout\n"
            "Search.lean:3:1: error: Application type mismatch: The argument\n"
            "  dest\nhas type\n  List Nat\nbut is expected to have type\n  List Int\n"
            "Search.lean:4:1: warning: irrelevant warning\n  warning detail\n"
            "Search.lean:4:2: error(lean.synthInstanceFailed): failed to synthesize\n"
            "  HAdd Nat (List (List Nat)) ?m.407\n"
            "  rows=[[0,0]]\n/tmp/synthetic/secret\n"
            "ExamLP.lean:4:1: error: from another module\n  imported detail\n"
            "Search.lean:4:3: error: aborting evaluation since the expression depends on 'sorry'\n"
            "To attempt to evaluate anyway use '#eval!'.\n"
            "Search.lean:6:0: error: wrapper\n  hidden output\n"))
        previous = dict(status="rejected", source="first\nsecond",
                        reason=search._diagnosis(b"first\nsecond", err))
        prompt = examprompts.finder("check", turn=2, remaining=4500, previous=previous)["input"]
        self.assertIn(r"submission.finder:1:1: error: Application type mismatch: The argument\n"
                      r"  dest\nhas type\n  List Nat\nbut is expected to have type\n  List Int\n"
                      r"submission.finder:2:2: error: failed to synthesize\n"
                      r"  HAdd Nat (List (List Nat)) ?m.407", prompt)
        for hidden in ("private stdout", "rows=[[", "/tmp/", "warning", "imported detail",
                       "another module", "aborting evaluation", "wrapper", "hidden output", "#eval"):
            self.assertNotIn(hidden, prompt)

    def test_freeze_before_finder(self):
        with (patch.object(exam, "library") as lib, patch.object(exam, "admit") as admit,
              patch.object(search, "read_program") as read, patch.object(search, "run") as run):
            admit.return_value.__enter__.return_value = (None, 'a'*64)
            result = exam.submission(exam.HERE/"price.json", expected='b'*64,
                                     search_path="missing", rung="intermediate")
            self.assertEqual((result["stage"], result["status"], result["credit"]),
                             ("rule", "rejected", False))
            lib.assert_called_once_with(False)
            read.assert_not_called()
            run.assert_not_called()

    def test_invalid_requests(self):
        for opts in (dict(table=0), dict(rung="pilot"), dict(search_path="file"),
                     dict(search_path="file", table=0, rung="pilot"),
                     dict(search_path="file", table=315, data_path="file"),
                     dict(search_path="file", rung="other")):
            with self.assertRaises(ValueError):
                exam.submission("unread", **opts)
        with self.assertRaises(exam.ExamError):
            search.find(None, b"", 999999)
        with TemporaryDirectory() as tmp:
            file = Path(tmp)/"find"
            for src in (b"", b"\xff", b"\0", b"x"*(search.MAX_SOURCE+1)):
                file.write_bytes(src)
                with self.assertRaises(exam.ExamError):
                    search.read_program(file)

    def test_panel_keeps_failures_and_stops_on_unavailable(self):
        cases = [exam.ExamError("resource", "limit"), dict(code=321, data=[]),
                 dict(code=11502, data=[])]
        with (patch.object(search, "engine"), patch.object(search, "find", side_effect=cases),
              patch.object(exam, "apply", side_effect=[exam.ExamError("rejected", "bad"), None])):
            results = search.run(None, b"", (0, 321, 11502))
            self.assertEqual([r["status"] for r in results], ["resource", "rejected", "proved"])
            self.assertEqual([r["stage"] for r in results[:2]], ["search", "evidence"])
        with (patch.object(search, "engine"),
              patch.object(search, "find", side_effect=exam.ExamError("unavailable", "sandbox"))):
            with self.assertRaisesRegex(exam.ExamError, "sandbox"):
                search.run(None, b"", (0, 321))


@unittest.skipUnless(os.environ.get("OEL_EXAM_NATIVE") == "1", "requires OS sandbox and Lean")
class Native(unittest.TestCase):
    def test_finder_mismatch_preserves_both_types(self):
        src = (exam.HERE/"PriceSearch.lean").read_bytes()
        broken = src.replace(b"return some [dest.map Int.ofNat,", b"return some [dest,", 1)
        self.assertNotEqual(broken, src)
        with self.assertRaises(exam.ExamError) as err:
            search.smoke(broken)
        shown = examprompts._diagnostics(str(err.exception))
        self.assertIn("Application type mismatch", shown)
        self.assertIn("has type\n  List Nat\nbut is expected to have type\n  List Int", shown)
        self.assertNotIn("aborting evaluation", shown)
        self.assertNotIn("#eval", shown)

    def test_smoke_uses_real_line_numbers_and_accepts_none(self):
        src = b"def search (_ : List (List Nat)) : Option (List (List Int)) :=\n  "
        with self.assertRaisesRegex(exam.ExamError, "submission.finder:2:7: error:.*missingData"):
            search.smoke(src + b"some missingData")
        self.assertIsNone(search.smoke(src + b"none"))

    def test_empty_witness(self):
        result = exam.submission(exam.HERE/"erase.json", search_path=exam.HERE/"EraseSearch.lean",
                                 rung="pilot")
        self.assertTrue(result["credit"], result)
        self.assertEqual(result["cases"], [dict(code=0, data=[], status="proved")])

    def test_search_boundary_and_helpers(self):
        with search.engine() as runner:
            self.assertFalse((runner.cwd/"ExamControls.olean").exists())
            self.assertFalse((runner.cwd/"ExamBank.olean").exists())
            with self.assertRaises(exam.ExamError) as err:
                search.find(runner, (exam.HERE/"EraseSearch.lean").read_bytes(), 315)
            self.assertEqual(err.exception.status, "miss")
            bad = b'def search (_ : List (List Nat)) : Option (List (List Int)) := some [[2^63]]'
            with self.assertRaisesRegex(exam.ExamError, "signed integers"):
                search.find(runner, bad, 0)
            self.assertFalse((runner.cwd/"export.terms").exists())
            source = (exam.HERE/"PriceSearch.lean").read_bytes()
            (runner.cwd/"Examples.lean").write_bytes(b"import ExamLP\n" + source + b"""
#guard readers.length == 229
#guard (ExamLP.solve 1 [([(0,-1), (0,-1)], -1)]) == some [1]
#guard (ExamLP.solve 1 [([(0,1)], 0), ([(0,-1)], -1)]) == none
#guard (ExamLP.solve 1 [([(1,1)], -1)]) == none
""")
            runner.run([*exam.FLAGS, "Examples.lean"])
