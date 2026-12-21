"""M10 sample separation, scheduling, persistence and portable fitting."""

import copy
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orbitlab import proof_data, proof_models, proof_policy, proof_run


def sample():
    rows = []
    for i in range(24):
        j = i % 4
        rows.append({"code": i, "family": str(i//2), "split": "development",
                     "signals": {v: {"two_ones": int(j == 1), "growth": float(j == 2)}
                                 for v in "GBORKD"},
                     "costs": dict.fromkeys("GBORKD", 0.001),
                     "C": {"status": "checked" if j in (1, 3) else "exhausted", "seconds": 0.6},
                     "P": {"status": "checked" if j in (2, 3) else "exhausted", "seconds": 0.6}})
    return rows


class ProofDataTests(unittest.TestCase):
    def test_partition_is_whole_and_complete(self):
        population = proof_data.population()
        by_code = {r["code"]: r for r in population}
        self.assertEqual(len(by_code), 4176)
        self.assertEqual(sum(r["split"] == "evaluation" for r in population), 990)
        self.assertEqual(sum(r["split"] == "development" for r in population), 3135)
        for code in proof_data.RETIRED | {9393, 28929, 19278, 28922}:
            self.assertEqual(by_code[code]["split"], "retired")
        groups = {}
        for row in population:
            self.assertEqual(groups.setdefault(row["rule"], row["family"]), row["family"])
            self.assertEqual(groups.setdefault(("split", row["family"]), row["split"]), row["split"])
        self.assertEqual(len({r["family"] for r in population}), 1245)

    def test_attempt_status_and_exclusive_counts(self):
        rows = sample()
        rows[0]["C"] = {"status": "timeout", "seconds": 1.03}
        proof_data.validate_labels(rows, 1)
        totals = proof_data.overlap(rows)
        self.assertEqual(totals["gain_over_best_single"], 0.25)
        self.assertEqual(totals["union"], 18)
        self.assertEqual(totals["timeouts"], 1)
        for status in ("error", "invalid", "checked"):
            rows[0]["C"]["status"] = status
            with self.assertRaises(ValueError):
                proof_data.validate_labels(rows, 1)

    def test_costs_and_fallback(self):
        row = sample()[1]
        simulate = proof_policy.simulate
        self.assertEqual(simulate(row, 1, "P"), (0, 1, 0))
        self.assertEqual(simulate(row, 1, "C", 0.41), (0, 1, 0))
        self.assertEqual(simulate(row, 1, "C", 0.4), (1, 1, 1))
        self.assertEqual(simulate(row, 1, "P", share=0.25), (1, 0.85, 0))
        row["P"] = {"status": "timeout", "seconds": 1.2}
        self.assertEqual(simulate(row, 1, "P"), (0, 1, 0))
        self.assertEqual(simulate(row, 1, "P", share=0.25), (1, 0.85, 0))

    def test_grouped_prediction_and_missing_inputs(self):
        rows = sample()
        for train, valid in proof_models.folds(rows):
            self.assertFalse({r["family"] for r in train} & {r["family"] for r in valid})
        predictions, selection, scores = proof_models.compare(rows, 1, False)
        self.assertEqual(len(predictions), 24)
        self.assertEqual(set(selection["learners"]), set(proof_data.VIEWS))
        self.assertLessEqual(scores["policies"]["GBO"]["proved"], 18)
        self.assertEqual(scores["diagnostic"]["gain_over_best_fixed"], 0.25)
        self.assertEqual(set(predictions[0]["views"]), set(proof_data.VIEWS))
        changed = copy.deepcopy(rows)
        for r in changed:
            r["filename"] = "labels"
            r["proof"] = r["C"]["status"]
        changed[0]["C"]["status"] = "checked"
        before = predictions[0]["views"]
        after = proof_models.compare(changed[::-1], 1, False)[0][0]["views"]
        for v in proof_data.VIEWS:
            for k in ("C", "P", "first"):
                self.assertEqual(before[v][k], after[v][k])
        del rows[0]["P"]
        with self.assertRaisesRegex(ValueError, "missing"):
            proof_models.compare(rows, 1, False)

    def test_locked_models_and_forbidden_splits(self):
        rows = sample()
        _, lock, _ = proof_models.compare(rows, 1, False)
        fresh = [dict(r, code=r["code"]+50, family="x"+r["family"], split="evaluation") for r in rows]
        args = {"training": rows, "locked": lock}
        _, locked, scores = proof_models.compare(fresh, 1, False, **args)
        self.assertEqual(locked, lock)
        self.assertEqual(scores["comparison"]["baseline"], lock["baseline"])
        with self.assertRaisesRegex(ValueError, "selection"):
            proof_models.compare(fresh, 1, False, training=rows, locked=dict(lock, baseline=""))
        fresh[0]["family"] = rows[0]["family"]
        with self.assertRaisesRegex(ValueError, "split"):
            proof_models.compare(fresh, 1, False, **args)
        with self.assertRaisesRegex(ValueError, "development"):
            proof_models.compare(fresh[2:], 1, False)


class JobTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"run"
        rows = [{"code": i, "family": str(i), "split": "development" if i < 5 else "evaluation",
                 "rule": str(i)} for i in range(8)]
        for obj, name, value in [
            (proof_data, "population", rows), (proof_data, "observe", {"signals": sample()[0]["signals"],
                                                                      "costs": sample()[0]["costs"]}),
            (proof_run.backend, "prepare", {}), (proof_run.backend, "width_pass", False),
            (proof_run.backend, "search", {"status": "exhausted", "seconds": .25}),
        ]:
            mock = patch.object(obj, name, return_value=value)
            setattr(self, name, mock.start())
            self.addCleanup(mock.stop)

    def test_resume_refit_and_frozen_evaluation(self):
        paused = proof_run.run(self.path, phase="development", max_new=2, seconds=1)
        self.assertEqual(paused["measured"], 2)
        self.assertEqual(self.search.call_count, 4)
        with self.assertRaisesRegex(ValueError, "resume"):
            proof_run.run(self.path, resume=True, seconds=3)
        report = proof_run.run(self.path, resume=True)
        self.assertEqual(self.search.call_count, 10)
        self.assertEqual(report["overlap"]["neither"], 5)
        self.assertFalse(report["diagnostic"]["ten_per_side"])
        refit = self.path.parent / "refit"
        proof_run.fit(self.path, refit, False)
        self.assertEqual(self.search.call_count, 10)
        result = proof_run.run(self.path.parent/"evaluation", evaluate=refit)
        self.assertEqual(result["phase"], "evaluation")
        self.assertEqual(self.search.call_count, 16)
        with self.assertRaisesRegex(ValueError, "complete"):
            proof_run.run(self.path, resume=True)
        (refit / "features.json").write_text("{}", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "changed"):
            proof_run.load_development(refit)

    def test_checkpoint_and_errors_fail_closed(self):
        proof_run.run(self.path, phase="development", max_new=1, seconds=1)
        db = sqlite3.connect(self.path/"state.sqlite")
        with db:
            db.execute("UPDATE measurements SET body = '{}'")
        db.close()
        with self.assertRaisesRegex(ValueError, "checkpoint"):
            proof_run.run(self.path, resume=True)
        self.search.return_value = {"status": "error", "seconds": 0.0}
        with self.assertRaisesRegex(ValueError, "proof attempt failed"):
            proof_run.run(self.path.parent/"failed", phase="development", seconds=1)
        self.assertFalse((self.path.parent/"failed"/"complete.json").exists())
