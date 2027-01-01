"""Read synthetic ledgers. Never look for a user journal or a credential."""
from contextlib import closing, nullcontext
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import examattempt, examdriver, examiner, exammeter, exampilotreport, examsearch


PRIVATE = "private-field-not-for-export"
DIGEST = sha256(b"fixture").hexdigest()


class PilotReport(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name)/PRIVATE

    def attach_manifest(self):
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("CREATE TABLE pilot_manifest (digest TEXT, manifest BLOB)")
            db.execute("INSERT INTO pilot_manifest VALUES (?, ?)", (DIGEST, b"fixture"))

    def test_rejects_corrupted_manifest(self):
        self.attach_manifest()
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("UPDATE pilot_manifest SET manifest=?", (b"altered",))
        with self.assertRaises(ValueError):
            self.partial([])

    def test_complete_fake_journal_and_frozen_misses(self):
        # All eight finders freeze on turn 2, but the last one misses.
        targets = [[dict(status=s, reason=PRIVATE)] for s in ["proved"]*7 + ["miss"]]
        rules = [examiner.ExamError("rejected", PRIVATE), nullcontext((None, "a"*64))]*8
        finders = [examiner.ExamError("rejected", PRIVATE), None]*8
        with (patch.object(examiner, "admit", side_effect=rules),
              patch.object(examsearch, "smoke", side_effect=finders),
              patch.object(examsearch, "run", side_effect=targets), patch("socket.socket") as sock):
            ledger = examdriver.simulate(self.path, "pilot", bank=object())
            self.attach_manifest()
            report = exampilotreport.build(self.path)
            self.assertEqual(report, exampilotreport.build(self.path))
            sock.assert_not_called()
        self.assertEqual((report["mode"], report["manifestSHA256"]), ("fake", DIGEST))
        self.assertEqual(report["status"], "completed")
        self.assertEqual(report["proofs"], 7)
        self.assertEqual([a["arm"] for a in report["attempts"]],
                         ["feedback", "retry", "retry", "feedback"]*2)
        self.assertEqual(report["attempts"][-1]["status"], "miss")
        self.assertEqual(report["totals"]["chargedMicros"], ledger["chargedMicros"])
        self.assertEqual(report["totals"]["cachedTokens"], 0)
        self.assertEqual(report["totals"]["calls"], 32)
        for stage in ("rule", "finder"):
            self.assertEqual(report[stage]["repairAttempts"], 8)
            self.assertEqual(report[stage]["repairSuccesses"], 8)
            self.assertEqual(report[stage]["turns"][1], dict(turn=2, calls=8, successes=8))
        for leaked in (PRIVATE, "missingData", "def search", "fake-pilot-", "suppose", "spent"):
            self.assertNotIn(leaked, json.dumps(report))

    def partial(self, calls, status="halted", scenario="live-pilot", history=()):
        remaining = 3584000 - sum(c["chargedMicros"] + c["heldMicros"] for c in calls)
        ledger = dict(scenario=scenario, status=status, limitMicros=3584000, reason=PRIVATE,
                      calls=calls, availableMicros=remaining)
        with (patch.object(exammeter, "inspect", return_value=ledger),
              patch.object(examattempt, "history", return_value=history)):
            return exampilotreport.build(self.path)

    def event(self, turn=1, cached=0):
        usage = dict(input_tokens=45, output_tokens=31, total_tokens=76,
                     input_tokens_details=dict(cached_tokens=cached, cache_write_tokens=0),
                     output_tokens_details=dict(reasoning_tokens=24))
        receipt = dict(model="gpt-6.2-sol", service_tier="default", usage=usage, id=PRIVATE)
        return dict(arm="feedback", pair=1, turn=turn, kind="rule", outcome="rejected",
                    inputTokens=45, outputTokens=31, reasoningTokens=24, chargedMicros=400,
                    heldMicros=0, countedInput=45, maxOutput=12000, receipt=receipt,
                    answer=PRIVATE, request=PRIVATE)

    def test_partial_counts_one_repaired_attempt_and_keeps_hold(self):
        self.attach_manifest()
        calls = [self.event(t) for t in range(1, 4)]
        calls[-1]["outcome"] = "accepted"
        calls.append(dict(self.event(), kind="finder", outcome="unreconciled", heldMicros=56000,
                          chargedMicros=0, inputTokens=None, outputTokens=None, reasoningTokens=None))
        report = self.partial(calls)
        self.assertEqual(report["mode"], "live")
        self.assertEqual(report["totals"], dict(calls=4, unknownCalls=1, cachedTokens=None,
                         inputTokens=135, outputTokens=93, reasoningTokens=72, chargedMicros=1200,
                         heldMicros=56000))
        self.assertEqual(report["availableMicros"], 3584000-57200)
        self.assertEqual(report["rule"]["repairAttempts"], 1)
        self.assertEqual(report["rule"]["repairSuccesses"], 1)
        self.assertEqual(report["finder"]["repairAttempts"], 0)
        row, = report["attempts"]
        self.assertEqual((row["status"], row["ruleTurn"], row["finderTurn"]), ("partial", 3, 0))
        self.assertFalse(row["credit"])
        self.assertNotIn(PRIVATE, json.dumps(report))

    def test_cache_must_be_a_known_subset(self):
        self.attach_manifest()
        self.assertEqual(self.partial([self.event()])["totals"]["cachedTokens"], 0)
        for value in (True, None, -1, 2, PRIVATE):
            with self.assertRaises(ValueError):
                self.partial([self.event(cached=value)])
        invalid = self.event()
        invalid["receipt"]["usage"]["total_tokens"] += 1
        with self.assertRaises(ValueError):
            self.partial([invalid])

    def test_interruption_before_first_attempt(self):
        self.attach_manifest()
        empty = self.partial([], status="running")
        self.assertEqual(empty["attempts"], [])
        self.assertEqual(empty["proofs"], 0)
        self.assertEqual(empty["availableMicros"], 3584000)
        waiting = dict(self.event(), outcome="reserved", inputTokens=None, outputTokens=None,
                       reasoningTokens=None, heldMicros=144000, chargedMicros=0, receipt=None)
        self.assertEqual(self.partial([waiting], status="running")["totals"]["unknownCalls"], 1)

    def test_private_values_cannot_become_labels_or_counts(self):
        with self.assertRaises(ValueError):
            self.partial([])
        self.assertFalse(self.path.exists())
        self.attach_manifest()
        for field in ("arm", "pair", "turn", "reasoningTokens", "kind"):
            with self.assertRaises(ValueError) as caught:
                self.partial([dict(self.event(), **{field: PRIVATE})])
            self.assertNotIn(PRIVATE, str(caught.exception))
        for options in (dict(status=PRIVATE), dict(scenario="normal"), dict(status="completed")):
            with self.assertRaises(ValueError):
                self.partial([], **options)
        with self.assertRaises(ValueError):
            self.partial([], history=[dict(outcome=dict(arm="retry", pair=1, status=PRIVATE,
                                                         credit=False))])
