"""The new treatments must change guidance and scheduling only."""
from dataclasses import replace
import gzip
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import audit_m15_scoring as audit
import m15_scoring as scoring
from oel import m15program as lang, m15proof


class ScoringTests(unittest.TestCase):
    plan = lang.Plan(("first", 1, 2, 1, 0), "flat", -1, (), ("first", True),
                     "flat", 1, 0, ("up", 1))

    def test_prefix_does_not_build_graph(self):
        t = scoring.Trial("evolution", 0)
        plan = replace(self.plan, source="prefix_only")
        self.assertEqual(lang.choose(t.history, plan)[1], [])
        self.assertEqual(t.attempt(plan)[0], 3)
        self.assertIn("motion", t.history)
        self.assertFalse(t.seen)
        self.assertEqual(t.tables, 0)

    def test_no_motion_promotion_from_empirical_success(self):
        t = scoring.Trial("prefix_eager", 0)
        alias = replace(self.plan, reader=("use", "gain"))
        t.history["gain"] = self.plan.reader, 1
        t.growth[self.plan.reader] = True, (1,), False, None
        def schedule(*args):
            yield alias, ()
            yield self.plan, ()
        with patch.object(scoring, "schedule", schedule), \
             patch.object(t, "attempt", return_value=(5, "price", ())):
            result = scoring.run_trial(t, 2, float("inf"), io.BytesIO())
        self.assertEqual(result["scores"], {2: 2})

    def test_lazy_checks_the_eligible_parent_once(self):
        alias = replace(self.plan, reader=("use", "motion"))
        def schedule(*args):
            yield alias, ()           # absent on admission
            yield self.plan, ()       # makes the alias available
            yield alias, (1, 1)       # no retroactive promotion
            yield alias, (2, 2)       # one evaluation
        t = scoring.Trial("prefix_lazy", 0)
        log = io.BytesIO()
        with patch.object(scoring, "schedule", schedule), \
             patch.object(m15proof, "kernel", return_value="test") as kernel:
            result = scoring.run_trial(t, 4, float("inf"), log)
        kernel.assert_called_once()
        self.assertEqual(result["birth"], 2)
        self.assertEqual(result["counts"], {"closed": 1})
        self.assertEqual(result["calls"], {"motion": 2})
        self.assertEqual(result["certificate"]["at"], 4)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "sample.gz"
            path.write_bytes(gzip.compress(log.getvalue()))
            saved = json.loads(json.dumps(result))
            audit.variant_tape(path, saved, 4)
            saved["birth"] = 1
            with self.assertRaisesRegex(ValueError, "winning parent"):
                audit.variant_tape(path, saved, 4)

    def test_common_prefix_with_real_scheduler(self):
        logs = []
        for method in scoring.VARIANTS:
            tape = io.BytesIO()
            trial = scoring.Trial(method, 6)
            scoring.run_trial(trial, 125, float("inf"), tape)
            logs.append([x for x in tape.getvalue().splitlines() if x.startswith(b"('P',")])
        self.assertEqual(len(logs[0]), 125)
        self.assertEqual(logs[0], logs[1])

    def test_saved_results(self):
        report = json.loads((audit.DEFAULT/"report.json").read_text())
        records = json.loads((audit.DEFAULT/"tapes.json").read_text())
        primary = audit.slots(report)
        audit.matched(report, primary, records)
        for seed in range(8):
            eager, lazy = [primary[m, seed] for m in scoring.VARIANTS]
            self.assertEqual(eager["birth"], lazy["birth"])
            for field in ("plan", "reader", "prices"):
                self.assertEqual(eager["certificate"][field], lazy["certificate"][field])
        next(r for r in records if r["method"] == "prefix_lazy")["prefix"] = "different"
        with self.assertRaisesRegex(ValueError, "different admissions"):
            audit.matched(report, primary, records)
