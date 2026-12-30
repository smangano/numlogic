"""Independent derivations, chronological lookup and exact dependencies."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import d2
from oel import d2audit, d2counterexamples, d2journal, d2lean, d2memory
from oel import d2proofmemory as pm
from oel.__main__ import read


def plan():
    return read(d2.EXAMPLES / "counterexample-plan.json")


def saved():
    return read(d2.EXAMPLES / "proof-memory.json")


class ProofMemory(unittest.TestCase):
    def test_frozen_ledger_and_fresh_replay(self):
        data = saved()
        audit = pm.verify(plan(), data, replay=True)
        self.assertEqual(audit["replayed"], 36)
        self.assertEqual(audit["proofs"], {"direct": 6, "lookup": 9, "revisit": 12})
        direct, lookup, revisit = data["arms"]
        self.assertEqual(direct["summary"]["open"], [7, 10, 13, 16, 21, 31])
        self.assertEqual(lookup["summary"]["derived"], [13, 21, 31])
        self.assertEqual(revisit["summary"]["open"], [])
        for arm in data["arms"]:
            self.assertEqual(len(arm["summary"]["refuted"]), 24)
        self.assertEqual([(r["seq"], r["source"], r["closed"]) for r in revisit["rows"]
                          if r["source"]], [(7, 12, 12), (10, 15, 15), (13, 8, 13),
                                             (16, 35, 35), (21, 18, 21), (31, 4, 31)])

    def test_new_journals_and_real_event_numbers(self):
        # Test storage and scheduling on another ordering without launching Lean.
        # The frozen stream above also gets a separate, real Lean replay.
        fixture = dict(plan(), order_seed=4, slopes=[2])
        with TemporaryDirectory() as tmp, patch.object(d2lean, "_check_generated"):
            report = pm.run(fixture, tmp)
            self.assertEqual(pm.verify(fixture, report)["replayed"], 0)
            for arm in report["arms"]:
                with d2memory.Memory(Path(tmp) / (arm["method"]+".sqlite")) as db:
                    snap = db.snapshot()
                d2audit.verify(snap)
                events = snap["events"]
                self.assertEqual(len(events), 18 + len(arm["summary"]["derived"]))
                count = 0
                for event in events:
                    if event["kind"] == "attempt":
                        count += 1
                        continue
                    row = arm["rows"][int(event["title"].split()[-1])-1]
                    cited = events[event["premises"][0]-1]
                    self.assertLess(cited["seq"], event["seq"])
                    self.assertEqual(cited["title"], f"Proposal {row['source']}")
                    self.assertEqual(count, row["closed"])
            with self.assertRaises(FileExistsError):
                pm.run(fixture, tmp)

    def test_no_early_credit_and_no_trust_in_saved_links(self):
        for index, seq, fields in [(2, 7, dict(closed=7)), (1, 7, dict(source=12, closed=12)),
                                   (0, 13, dict(source=8, closed=13)), (2, 7, dict(source=8)),
                                   (0, 1, dict(word=[False])), (0, 4, dict(closed=True))]:
            report = saved()
            report["arms"][index]["rows"][seq-1].update(fields)
            with self.subTest(index=index, seq=seq, fields=fields), self.assertRaises(ValueError):
                pm.verify(plan(), report)
        for key in ("arms", "claims", "plan_id"):
            with self.assertRaises(ValueError):
                pm.verify(plan(), dict(saved(), **{key: None}))
        with self.assertRaises(ValueError):
            pm.verify(dict(plan(), order_seed=99), saved())

    def test_no_future_information_at_any_prefix(self):
        data = saved()
        proposals = d2counterexamples.stream(plan())
        for end in (7, 12, 13, 34):
            with TemporaryDirectory() as tmp, patch.object(d2lean, "_check_generated"):
                path = Path(tmp) / "only-prefix.sqlite"
                d2journal.initialize(path)
                with d2memory.Memory(path) as journal:
                    actual = pm._policy("revisit", iter(proposals[:end]), journal)
                expected = deepcopy(data["arms"][2]["rows"][:end])
                for row in expected:
                    if (row["closed"] or 0) > end:
                        row.update(closed=None, source=None)
                self.assertEqual(actual["rows"], expected)

    def test_checker_failures_abort(self):
        with patch.object(d2lean, "replay", side_effect=RuntimeError("checker down")):
            with self.assertRaisesRegex(ValueError, "checker down"):
                pm.run(plan())
        with patch.object(d2lean, "replay", return_value=("", [])):
            with self.assertRaisesRegex(ValueError, "Lean disagrees"):
                pm.verify(plan(), saved(), replay=True)
