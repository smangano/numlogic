"""Budget, pairing and proof boundaries for the offline pilot."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import examattempt as trial, examdriver as driver, examiner as gate
from oel import examfake, exammeter, examprompts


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
        self.assertEqual((r["scenario"], r["limitMicros"], len(r["calls"])), ("pilot", 3136000, 24))
        for start, arm in enumerate(("feedback", "retry", "retry", "feedback") * 2):
            pair = start//2 + 1
            calls = r["calls"][3*start:3*start+3]
            self.assertEqual([(c["pair"], c["arm"]) for c in calls], [(pair, arm)] * 3)
            self.assertEqual([c["maxOutput"] for c in calls], [24000, 23500, 4000])
            self.assertEqual([c["reservedMicros"] for c in calls], [264000, 259000, 56000])
            self.assertEqual([c["outcome"] for c in calls], ["rejected", "accepted", "proved"])
            self.assertEqual([c["history"] for c in calls],
                             [pair-1, pair-1, 0] if arm == "feedback" else [0, 0, 0])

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
                                                  ("missing-usage", "halted", 264000, 1),
                                                  ("cutoff", "completed", 0, 1)):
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
        self.assertEqual([c["maxOutput"] for c in r["calls"]], [24000, 23920, 23840, 23760])
        self.assertIn("Previous draft", client.requests[-1]["input"])
        self.assertEqual(trial.history(self.path)[0]["outcome"]["status"], "unproved")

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
