"""Offline reports are bound to one history and never stand in for Lean."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import d2
from oel import d2audit, d2journal, d2lean, d2memory, d2receipt, weighted_kernel
from oel.__main__ import read


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        # Use the real recorder and translator, intercept only the kernel call.
        # The integration suite separately replays the bundled export in Lean.
        law = read(d2.EXAMPLES / "law.json")
        meta = dict(title="Test bound", origin="fixture")
        with tempfile.TemporaryDirectory() as tmp, patch.object(d2lean, "_check_generated"):
            path = Path(tmp) / "test.db"
            d2journal.initialize(path)
            with d2memory.Memory(path) as mem:
                mem.attempt(law, **meta)
                mem.note("No replay for this observation", **meta)
                law["law"]["body"][0] = "eq"
                mem.attempt(law, **meta)
                self.snapshot = mem.snapshot()
            self.copy = d2receipt.replayed_copy(self.snapshot, head=self.snapshot["head"])

    def test_old_exports_and_receipts_share_the_same_chain(self):
        d2receipt.validate(self.snapshot)
        self.assertNotIn("replay", self.snapshot)
        self.assertEqual(self.snapshot["head"], self.copy["head"])
        self.assertEqual(self.snapshot["events"], self.copy["events"])
        receipt = self.copy["replay"]
        self.assertEqual(receipt["checker"], weighted_kernel._PIN)
        self.assertEqual(receipt["basis"], d2memory.basis())
        self.assertEqual([(e["seq"], e["status"]) for e in receipt["events"]],
                         [(1, "proved"), (3, "refuted")])
        d2receipt.validate(self.copy)
        for snapshot in (self.snapshot, self.copy):
            self.assertEqual(d2audit.verify(snapshot)["replayed"], [])
        with self.assertRaisesRegex(ValueError, "history head"):
            d2receipt.replayed_copy(self.snapshot, head=d2journal.EMPTY)

    def test_receipt_cannot_bypass_a_failed_fresh_replay(self):
        before = deepcopy(self.copy)
        with patch.object(d2lean, "_check_generated", side_effect=RuntimeError("no Lean")) as check:
            with self.assertRaisesRegex(RuntimeError, "no Lean"):
                d2receipt.replayed_copy(self.copy)
            check.assert_called_once()
        self.assertEqual(self.copy, before)
        with patch.object(d2lean, "_check_generated") as check:
            d2receipt.replayed_copy(self.copy)
            self.assertEqual(check.call_count, 2)

    def test_refuse_partial_or_integrity_reports(self):
        for mode, replayed in (("Lean", [1]), ("integrity", [])):
            report = dict(head=self.snapshot["head"], mode=mode, replayed=replayed)
            with patch.object(d2audit, "verify", return_value=report):
                with self.assertRaisesRegex(RuntimeError, "incomplete"):
                    d2receipt.replayed_copy(self.snapshot)
            self.assertNotIn("replay", self.snapshot)

    def test_stale_changed_or_incomplete_receipt(self):
        receipt = self.copy["replay"]
        first, last = receipt["events"]
        for change in (dict(head=d2journal.EMPTY), dict(format="other"), dict(checker="other"),
                       dict(basis=d2journal.EMPTY), dict(time="2026-02-31T00:00:00Z"),
                       dict(time="2026-1-1T00:00:00Z"), dict(time=None), dict(extra=1),
                       dict(events=[first]), dict(events=[last, first]),
                       dict(events=[dict(first, seq=True), last]),
                       dict(events=[dict(first, id=last["id"]), last]),
                       dict(events=[first, dict(last, status="proved")])):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "receipt"):
                d2receipt.validate(dict(self.copy, replay=dict(receipt, **change)))
        for invalid in (None, [], {}, "checked"):
            with self.assertRaisesRegex(ValueError, "receipt"):
                d2receipt.validate(dict(self.copy, replay=invalid))
