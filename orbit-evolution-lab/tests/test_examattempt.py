"""Bounded rule repairs, persistent records and strict separation of proof credit."""
from copy import deepcopy
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import examattempt as trial, examcalibration as cal, examiner as gate, examprobe as probe


def sample(name):
    return gate.load(gate.HERE / (name+".json"))


class Limits(unittest.TestCase):
    def test_cost(self):
        self.assertEqual([cal.ceiling(cal.estimate(n)) for n in (4, 8, 32)],
                         ["$3.59", "$7.17", "$28.68"])
        self.assertEqual([cal.estimate(4, turns=i) for i in range(1, 5)],
                         [2_048_000, 3_200_000, 3_392_000, 3_584_000])
        self.assertEqual([cal.estimate(4, turns=i, finder_turns=1) for i in range(1, 5)],
                         [1_600_000, 2_752_000, 2_944_000, 3_136_000])
        for turns in (0, 3, True):
            with self.assertRaises(ValueError):
                cal.estimate(4, finder_turns=turns)
        for turns in (0, 5, False):
            with self.assertRaises(ValueError):
                cal.estimate(4, turns)

    def test_first_turn_caps_in_manual_transcripts(self):
        for part, limit in (("rule", 12000), ("finder", 4000)):
            spec = sample("lead")
            row = spec["turns"][0] if part == "rule" else spec["finder"]
            row["outputTokens"] = limit
            trial.validate(spec, True)
            row["outputTokens"] += 1
            with self.assertRaises(ValueError):
                trial.validate(spec, True)

    def test_manual_maximum_on_both_arms(self):
        for arm in ("feedback", "retry"):
            spec = sample("lead")
            spec["arm"] = arm
            spec["turns"] = [dict(spec["turns"][0], inputTokens=12000, outputTokens=6000)
                             for _ in range(4)]
            spec["finder"] = dict(inputTokens=8000, outputTokens=4000)
            trial.validate(spec, True)
            row = trial._ledger(spec)
            self.assertEqual((row["estimatedMicros"], row["calls"], row["remainingOutput"]),
                             (392000, 5, 0))
            for extra in (dict(arm="other"), dict(pair=True), dict(pair=33), dict(table=0),
                          dict(turns=[]), dict(turns=spec["turns"]+[spec["turns"][0]])):
                with self.assertRaises(ValueError):
                    trial.validate(dict(spec, **extra), True)
            for part in ("turn", "finder"):
                for k in ("inputTokens", "outputTokens"):
                    for value in (0, True, -1, 1.0, 6001 if part=="turn" and k=="outputTokens" else 12001):
                        bad = deepcopy(spec)
                        entry = bad["turns"][3] if part == "turn" else bad["finder"]
                        entry[k] = value
                        with self.assertRaises(ValueError):
                            trial.validate(bad, True)
            with self.assertRaises(ValueError):
                trial.validate(spec, False)

    def test_three_rehearsals(self):
        rehearsals = sample("report")["practice"]
        self.assertEqual([(r["status"],r["credit"]) for r in rehearsals],
                         [("proved", True), ("review", False), ("refuted", False)])
        for row in rehearsals:
            self.assertEqual(row["spent"], 0)
            self.assertEqual(row["calls"], len(row["turns"])+1)
            self.assertEqual(row["estimatedMicros"], trial._ledger(sample(row["id"]))["estimatedMicros"])
            if not row["credit"]:
                self.assertNotIn("ruleDigest", row)
                self.assertEqual(probe.classify(row["cases"]), row["status"])
                self.assertEqual([r["code"] for r in row["cases"]], [5022, *probe.GROWING])

    def test_misses_are_marked_and_errors_stay_inconclusive(self):
        target = dict(code=5022, growing=False, result="true")
        left, right = [dict(code=c, growing=True, result="false") for c in probe.GROWING]
        self.assertEqual(probe.classify([target, left, right]), "review")
        self.assertEqual(probe.classify([target, left]), "inconclusive")
        for code in (0, 11502):
            self.assertEqual(probe.classify([dict(target, code=code), left, right]), "qualification")
        for code, label in ((5022, "review-missing"), (11502, "qualification-missing")):
            self.assertEqual(probe.classify([dict(target, code=code), left, dict(right, result="miss")]),
                             label)
        for status in ("resource", "rejected"):
            self.assertEqual(probe.classify([target, left, dict(right, result=status)]), "inconclusive")
            self.assertEqual(probe.classify([dict(target, result=status), left, right]), "inconclusive")
        self.assertEqual(probe.classify([dict(left, result="true")]), "refuted")
        for code in probe.GROWING:
            with self.assertRaises(gate.ExamError):
                gate.evidence(dict(code=code, data=[]))

    def test_copy_distinct_witnesses_to_growing_tables(self):
        cases = [dict(code=321, growing=False, result="true", data=[[1]]),
                 dict(code=11502, growing=False, result="true", data=[[1]]),
                 dict(code=13377, growing=False, result="true", data=[[2]]),
                 dict(code=23649, growing=False, result="false", data=[[3]]),
                 dict(code=21566, growing=True, result="miss"),
                 dict(code=42390, growing=True, result="false", data=[[2]])]
        with patch.object(probe, "_evaluate", return_value="false"):
            copies = list(probe._cross_checks(None, cases))
        self.assertEqual([(r["code"], r["fromCode"]) for r in copies],
                         [(21566, 321), (21566, 13377), (42390, 321)])
        self.assertEqual(probe.classify(cases+copies), "qualification-missing")
        copies[0]["result"] = "resource"
        self.assertEqual(probe.classify(cases+copies), "inconclusive")
        copies[1]["result"] = "true"
        self.assertEqual(probe.classify(cases+copies), "refuted")
        self.assertEqual(probe.classify(copies+cases), "refuted")

    def test_digest_and_verdict_drift(self):
        a = dict(turns=[dict(status="accepted")], ruleDigest="a"*64)
        r = dict(turns=[dict(status="rejected")])
        trial._check_replay(a, a)
        trial._check_replay(r, dict(turns=r["turns"]+a["turns"], ruleDigest=a["ruleDigest"]))
        for before, after in ((a, dict(a, ruleDigest="b"*64)), (a, r), (r, a)):
            with self.assertRaisesRegex(ValueError, "changed during replay"):
                trial._check_replay(before, after)

    def test_no_probe_on_infrastructure_failure(self):
        with patch.object(gate, "admit", side_effect=gate.ExamError("unavailable", "no sandbox")), \
             patch.object(probe, "run") as run, TemporaryDirectory() as tmp:
            path = Path(tmp)/"attempt.db"
            with self.assertRaisesRegex(gate.ExamError, "sandbox"):
                trial.attempt(gate.HERE/"lead.json", path, gate.HERE/"EmptySearch.lean", bank=tmp)
            run.assert_not_called()
            self.assertEqual(trial.history(path), [])

    def test_early_stop_and_safe_resume(self):
        spec = sample("lead")
        spec.pop("finder")
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"attempt.db"
            src = Path(tmp)/"turns.json"

            def run(doc, finder=None):
                src.write_text(json.dumps(doc))
                return trial.attempt(src, path, finder, bank=tmp)

            with patch.object(gate, "admit", side_effect=gate.ExamError("debt", "open")):
                first = run(spec)
                self.assertEqual((first["status"], first["credit"]), ("repair", False))
                self.assertIn("obligations", first["turns"][0])
                with self.assertRaisesRegex(ValueError, "rewrite"):
                    run(dict(spec, turns=[dict(spec["turns"][0], inputTokens=9000)]))
                spec["turns"] *= 4
                self.assertEqual(run(spec)["status"], "unproved")
                self.assertEqual(len(trial.history(path)), 1)
                bad = Path(tmp)/"empty.lean"
                bad.write_text("")
                final = dict(spec, finder=sample("lead")["finder"])
                self.assertEqual(run(final, bad)["status"], "rejected")
                with self.assertRaisesRegex(ValueError, "already used"):
                    run(final, bad)
            with patch.object(gate, "admit") as admit:
                admit.return_value.__enter__.return_value = (None, "a"*64)
                with self.assertRaisesRegex(ValueError, "already accepted"):
                    run(dict(spec, arm="retry"))
                self.assertEqual(admit.call_count, 1)
                hit = run(dict(spec, arm="retry", turns=spec["turns"][:1]))
                self.assertEqual((hit["status"], hit["credit"]), ("accepted", False))
                with self.assertRaisesRegex(ValueError, "no more"):
                    run(dict(spec, arm="retry", turns=spec["turns"][:2]))


@unittest.skipUnless(os.environ.get("OEL_EXAM_NATIVE")=="1", "requires OS sandbox and Lean")
class Native(unittest.TestCase):
    def test_no_proof_declaration_or_control_lookup(self):
        with gate.library() as bank:
            with probe.candidate(bank, "fun _ _ => true") as (folder, _):
                self.assertFalse((folder/"ExamRule.olean").exists())
                self.assertFalse((folder/"ExamAudit.olean").exists())
                self.assertFalse((bank/"ExamGrowing.olean").exists())
                with self.assertRaisesRegex(gate.ExamError, "unknown|Unknown"):
                    gate._build(gate.Runner(folder), "Leak", "import Candidate\n#check Submitted.sound\n")
            for check in ("fun _ _ => by sorry", "fun _ _ => sorryAx Bool true"):
                with self.assertRaises(gate.ExamError):
                    with probe.candidate(bank, check):
                        self.fail("forbidden term bypassed the check gate")
            with self.assertRaisesRegex(gate.ExamError, "public calibration"):
                probe.run(bank, "fun _ _ => true", b"", [999999])

    def test_selective_finder_cannot_hide_counterexample(self):
        # Claude's check accepts [[1]] regardless of the table. Its finder
        # deliberately supplies [[0]] instead on both growing controls.
        path = gate.d222tasks.ROOT / "claude/review/checks/oel-compiler-feedback"
        with TemporaryDirectory() as tmp:
            result = trial.attempt(path/"magic.json", Path(tmp)/"test.db", path/"Magic.lean")
        self.assertEqual((result["status"], result["credit"]), ("refuted", False))
        self.assertEqual([case["result"] for case in result["cases"]],
                         ["true", "false", "false", "true", "true"])
        self.assertEqual([case["fromCode"] for case in result["cases"][3:]], [5022,5022])

    def test_incremental_repair(self):
        with TemporaryDirectory() as tmp, gate.library() as bank:
            path = Path(tmp)/"trial.db"
            prefix = Path(tmp)/"partial.json"
            first = sample("repair")
            first.pop("finder")
            first["turns"].pop()
            prefix.write_text(json.dumps(first))
            result = trial.attempt(prefix, path, bank=bank)
            self.assertEqual(result["status"], "repair")
            self.assertIn("submission.proof", result["turns"][0]["reason"])
            self.assertEqual(result["cases"], [])
            finished = trial.attempt(gate.HERE/"repair.json", path, gate.HERE/"EraseSearch.lean", bank=bank)
            self.assertTrue(finished["credit"])
            saved, = trial.history(path)
            self.assertEqual(saved["transcript"], sample("repair"))
            self.assertEqual(saved["outcome"], finished)
            self.assertEqual(saved["program"], (gate.HERE/"EraseSearch.lean").read_text())
