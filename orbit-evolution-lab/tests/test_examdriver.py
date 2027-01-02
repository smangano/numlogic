"""Budget, pairing and proof boundaries for the offline pilot."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import examattempt as trial, examdriver as driver, examiner as gate
from oel import examfake, exammeter, examprompts, examsearch


class Driver(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"new.sqlite"

    def test_published_reports(self):
        self.assertEqual(examprompts.examples(), gate.load(gate.HERE/"prompts.json"))
        report = gate.load(gate.HERE/"meter.json")
        self.assertEqual((report["spent"], report["approvedPairs"]), (0, 0))
        self.assertEqual(tuple(r["scenario"] for r in report["runs"]), driver.SCENARIOS)
        for r in report["runs"]:
            available = r["limitMicros"]
            for c in r["calls"]:
                self.assertGreaterEqual(available, c["reservedMicros"])
                if c["outcome"] != "unreconciled":
                    self.assertEqual(c["inputTokens"], c["countedInput"])
                    self.assertLessEqual(c["reasoningTokens"], c["outputTokens"])
                    self.assertEqual(c["chargedMicros"], 2*c["inputTokens"] + 10*c["outputTokens"])
                available -= c["chargedMicros"] + c["heldMicros"]
                self.assertEqual(c["availableMicros"], available)
            self.assertEqual(available, r["limitMicros"]-r["chargedMicros"]-r["heldMicros"])
        self.assertEqual((r["scenario"], r["limitMicros"], len(r["calls"])), ("pilot", 3584000, 32))
        for start, arm in enumerate(("feedback", "retry", "retry", "feedback") * 2):
            pair = start//2 + 1
            calls = r["calls"][4*start:4*start+4]
            self.assertEqual([(c["pair"], c["arm"]) for c in calls], [(pair, arm)] * 4)
            self.assertEqual([c["maxOutput"] for c in calls], [12000, 23500, 4000, 7880])
            self.assertEqual([c["reservedMicros"] for c in calls], [144000, 259000, 56000, 94800])
            self.assertEqual([c["outcome"] for c in calls], ["rejected", "accepted", "rejected", "proved"])
            self.assertEqual([c["history"] for c in calls],
                             [pair-1, pair-1, 0, 0] if arm == "feedback" else [0, 0, 0, 0])

    def test_cutoffs_are_billed_but_never_drafts(self):
        client = examfake.FakeClient("all-cutoff")
        with (patch.object(examfake, "FakeClient", return_value=client),
              patch.object(driver, "_parse_rule") as parse, patch.object(gate, "library") as bank,
              patch.object(gate, "screen_term") as screen, patch.object(driver, "_finder") as finder):
            report = driver.simulate(self.path, "all-cutoff")
        for blocked in (parse, bank, screen, finder):
            blocked.assert_not_called()
        self.assertEqual((len(client.counts), len(client.requests)), (2, 2))
        self.assertEqual(report["status"], "halted")
        self.assertEqual(report["reason"], "first two replies incomplete")
        self.assertEqual([r["arm"] for r in report["calls"]], ["feedback", "retry"])
        self.assertEqual(len(trial.history(self.path)), 2)
        for row in trial.history(self.path):
            self.assertEqual(row["transcript"]["turns"], [])
            self.assertEqual(row["outcome"]["turns"], [])
            self.assertEqual(row["outcome"]["status"], "incomplete")
            self.assertEqual(row["outcome"]["remainingOutput"], 12000)
            self.assertNotIn("proof", json.dumps(row))
        driver._check(report, trial.history(self.path))

    def test_later_cutoffs_do_not_trigger_opening_stop_or_enter_history(self):
        # First request is a complete malformed reply. Then the attempted
        # repair and every remaining first reply are cut short.
        client = examfake.FakeClient("pilot")
        with (patch.dict(examfake._SCRIPTS, pilot=("malformed",) + ("cutoff",)*8),
              patch.object(examfake, "FakeClient", return_value=client),
              patch.object(gate, "admit") as admit, patch.object(driver, "_finder") as finder):
            report = driver.simulate(self.path, "pilot", bank=object())
        admit.assert_not_called()
        finder.assert_not_called()
        self.assertEqual(report["status"], "completed")
        self.assertEqual(len(client.requests), 9)
        self.assertTrue(all(c["history"] == 0 for c in report["calls"]))
        self.assertNotIn("Earlier attempt", str(client.requests))
        self.assertEqual([len(a["transcript"]["turns"]) for a in trial.history(self.path)],
                         [1] + [0]*7)

    def test_incomplete_finder_ends_attempt_without_evaluation(self):
        with (patch.dict(examfake._SCRIPTS, normal=("valid", "cutoff")),
              patch.object(gate, "admit") as admit, patch.object(examsearch, "program") as program,
              patch.object(trial, "_finish") as evaluate):
            admit.return_value.__enter__.return_value = (None, "a"*64)
            report = driver.simulate(self.path, "normal", bank=object())
        program.assert_not_called()
        evaluate.assert_not_called()
        self.assertEqual([c["outcome"] for c in report["calls"]], ["accepted", "incomplete"])
        row = trial.history(self.path)[0]
        self.assertEqual(row["transcript"]["cutoff"]["kind"], "finder")
        self.assertEqual(row["outcome"]["finderTurns"], [])
        self.assertEqual(row["outcome"]["estimatedMicros"], report["chargedMicros"])
        self.assertFalse(row["outcome"]["credit"])

    def test_strict_rule_object(self):
        raw = (gate.HERE/"erase.json").read_text()
        self.assertEqual(driver._rule(raw), json.loads(raw))
        for text in ('{"check": "extra",' + raw.lstrip()[1:], raw + "{}", "~~~" + raw,
                     '[]', 'null', '[]' * 40000, '{"check":"", "proof":true,"obligations":[]}',
                     r'{"check":"\ud800", "proof":"", "obligations":[]}',
                     '{"check":"", "proof":"", "obligations":[1]}'):
            self.assertIsNone(driver._rule(text))

    def test_no_dispatch_or_credit_on_failure(self):
        with patch("socket.socket") as sock, patch.object(gate, "admit") as admit:
            for scenario, status, held, count in (("cap", "halted", 0, 0),
                                                  ("missing-usage", "halted", 144000, 1)):
                path = self.path.with_name(scenario)
                r = driver.simulate(path, scenario)
                self.assertEqual((r["status"], r["heldMicros"], len(r["calls"])), (status, held, count))
                self.assertFalse(any(t["outcome"]["credit"] for t in trial.history(path)))
                with self.assertRaises(FileExistsError):
                    driver.simulate(path, scenario)
                with self.assertRaisesRegex(ValueError, "read-only"):
                    trial.attempt(gate.HERE/"repair.json", path, gate.HERE/"EraseSearch.lean")
            admit.assert_not_called()
            sock.assert_not_called()

    def test_four_malformed_turns_and_no_finder(self):
        client = examfake.FakeClient("bad-json")
        with patch.dict(examfake._SCRIPTS, {"bad-json": ("malformed",)*4}), \
                patch.object(examfake, "FakeClient", return_value=client):
            r = driver.simulate(self.path, "bad-json", bank=object())
        self.assertEqual([c["outcome"] for c in r["calls"]], ["malformed"]*4)
        self.assertEqual([c["maxOutput"] for c in r["calls"]], [12000, 23920, 23840, 23760])
        repair = json.loads(client.requests[-1]["input"].split("Previous draft in this attempt\n")[1])
        self.assertEqual(repair["raw"], '{"check":')
        self.assertIn("JSON line 1, column 10", repair["parser"])
        self.assertEqual(trial.history(self.path)[0]["outcome"]["status"], "unproved")

    def test_newline_in_rule_preserves_own_draft_only_for_repair(self):
        rule = gate.load(examsearch.CLAUDE_RULE)
        good = json.dumps(rule, ensure_ascii=False)
        bad = good.replace("\\n", "\n", 1)
        self.assertEqual(driver._rule(good), rule)
        obj, reason = driver._parse_rule(bad)
        self.assertIsNone(obj)
        self.assertIn("Invalid control character", reason)
        prev = dict(rule=obj, status="malformed", raw=bad, reason=reason)
        repair = examprompts.rule(2, 15000, previous=prev)["input"]
        data = json.loads(repair.split("Previous draft in this attempt\n")[1])
        self.assertEqual((data["raw"], data["parser"]), (bad, reason))
        self.assertEqual(examprompts._draft(prev, current=False), {"status": "malformed"})
        prev["raw"] = "λ"*32000
        clipped = examprompts._draft(prev, current=True)["raw"]
        self.assertIn("[omitted]", clipped)
        self.assertLess(len(clipped.encode()), 9600)

    def test_finder_repair_gets_only_synthetic_error_before_freeze(self):
        # The target would reject even the revised program. That outcome
        # cannot trigger a further repair or supply a target hint.
        client = examfake.FakeClient("normal")
        err = gate.ExamError("rejected", "submission.finder:101:27: error: Unknown identifier missingData")
        with patch.dict(examfake._SCRIPTS, {"normal": ("valid", "invalid-finder", "finder")}), \
                patch.object(examfake, "FakeClient", return_value=client), \
                patch.object(gate, "admit") as admit, \
                patch.object(examsearch, "smoke", side_effect=[err, None]) as smoke, \
                patch.object(examsearch, "run") as evaluate:
            admit.return_value.__enter__.return_value = (None, "a"*64)

            def target(session, program, codes):
                self.assertEqual(smoke.call_count, 2)
                self.assertEqual(len(client.requests), 3)
                self.assertEqual(exammeter.inspect(self.path)["calls"][-1]["outcome"], "frozen")
                self.assertEqual(program, smoke.call_args.args[0])
                return [dict(status="miss", reason="target-only diagnostic")]

            evaluate.side_effect = target
            r = driver.simulate(self.path, "normal", bank=object())
        evaluate.assert_called_once()
        self.assertEqual([c["outcome"] for c in r["calls"]], ["accepted", "rejected", "miss"])
        repair = client.requests[-1]["input"]
        self.assertIn("submission.finder:101:27: error:", repair)
        self.assertNotIn("target-only diagnostic", repair)
        row = trial.history(self.path)[0]["outcome"]
        self.assertEqual([n["status"] for n in row["finderTurns"]], ["rejected", "frozen"])
        self.assertEqual(row["calls"], 3)
        self.assertEqual(row["estimatedMicros"], r["chargedMicros"])
        self.assertFalse(row["credit"])

    def test_target_miss_does_not_unlock_a_finder_repair(self):
        with patch.object(gate, "admit") as admit, patch.object(examsearch, "smoke"), \
                patch.object(examsearch, "run", return_value=[dict(status="miss")]):
            admit.return_value.__enter__.return_value = (None, "a"*64)
            r = driver.simulate(self.path, "normal", bank=object())
        self.assertEqual(r["status"], "completed")
        self.assertEqual([c["outcome"] for c in r["calls"]], ["accepted", "miss"])

    def test_failed_smoke_never_opens_target_or_retries_infrastructure_error(self):
        for state, expected, count in (("rejected", "completed", 3), ("unavailable", "halted", 2)):
            path = self.path.with_name(state)
            with patch.dict(examfake._SCRIPTS, {"normal": ("valid", "invalid-finder", "invalid-finder")}), \
                    patch.object(gate, "admit") as admit, \
                    patch.object(examsearch, "smoke", side_effect=gate.ExamError(state, "broken")), \
                    patch.object(trial, "_finish") as evaluate:
                admit.return_value.__enter__.return_value = (None, "a"*64)
                r = driver.simulate(path, "normal", bank=object())
            evaluate.assert_not_called()
            self.assertEqual((r["status"], len(r["calls"])), (expected, count))
            if state == "rejected":
                saved = trial.history(path)[0]
                self.assertIsNone(saved["program"])
                self.assertFalse(saved["outcome"]["credit"])

    def test_feedback_never_inherits_the_other_arm(self):
        client = examfake.FakeClient("pilot")
        create = client.create
        slots = list(driver._schedule("pilot"))

        def dispatch(**request):
            pair, arm = slots[len(client.requests)//4]
            reply = create(**request)
            # Separate markers distinguish same-arm memory from leakage.
            obj = dict(check="", proof=f"marker-{arm}-{pair}", obligations=[])
            reply["output"][0]["content"][0]["text"] = json.dumps(obj)
            return reply

        with patch.dict(examfake._SCRIPTS, {"pilot": ("valid",)*32}), \
                patch.object(client, "create", dispatch), \
                patch.object(examfake, "FakeClient", return_value=client):
            driver.simulate(self.path, "pilot", bank=object())
        self.assertEqual(len(client.requests), 32)
        for i, (pair, arm) in enumerate(slots):
            first, second = client.requests[4*i:4*i+2]
            self.assertEqual(first["input"].count("Earlier attempt"), pair-1 if arm == "feedback" else 0)
            for older in range(1, pair):
                self.assertEqual(f"marker-feedback-{older}" in first["input"], arm == "feedback")
                self.assertNotIn(f"marker-retry-{older}", first["input"])
            self.assertIn(f"marker-{arm}-{pair}", second["input"])

    @unittest.skipUnless(os.getenv("OEL_EXAM_NATIVE") == "1", "requires native sandbox")
    def test_failed_proof_still_gets_exactly_one_diagnostic_finder(self):
        client = examfake.FakeClient("normal")
        create = client.create

        def unproved(**kwargs):
            reply = create(**kwargs)
            output = reply["output"][0]["content"][0]
            if len(client.requests) <= 4:
                output["text"] = json.dumps(dict(check="fun _ _ => true", proof="", obligations=["pending"]))
            else:
                output["text"] = (gate.HERE/"EmptySearch.lean").read_text()
            return reply

        with patch.dict(examfake._SCRIPTS, {"normal": ("valid",)*4 + ("finder",)}), \
                patch.object(client, "create", unproved), \
                patch.object(examfake, "FakeClient", return_value=client):
            r = driver.simulate(self.path, "normal")
        self.assertEqual([c["outcome"] for c in r["calls"]], ["debt"]*4+["refuted"])
        self.assertNotIn("pending", client.requests[-1]["input"])
        self.assertFalse(trial.history(self.path)[0]["outcome"]["credit"])
        self.assertEqual(len(exammeter.inspect(self.path)["calls"]), 5)
