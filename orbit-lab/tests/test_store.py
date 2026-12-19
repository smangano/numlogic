"""Check batch atomicity, failure recovery and the M04 storage contract."""

import json
from contextlib import closing
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orbitlab import (GeneratorConfig, Rule, RunPlan, export_pair, inspect_run,
                      replay_export, resume_run, start_run)
from orbitlab import store
from orbitlab.manifest import digest, read_json, runtime
from orbitlab.reports import exact_json

ROOT = Path(__file__).resolve().parents[1]
CONFIG = GeneratorConfig.from_json((ROOT / "configs/demo.json").read_text(encoding="utf-8"))


class StoreTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "checkpoint #1?.sqlite"
        self.plan = RunPlan(CONFIG, 7, 32, 4, small_cutoff=4, batch_size=2)

    def test_rollback_failure_and_interrupt_then_retry_from_previous_commit(self):
        original = store._insert
        for error, status in [(RuntimeError("test fault"), "failed"), (KeyboardInterrupt(), "paused")]:
            with self.subTest(status=status):
                path = self.path.with_name(status + ".sqlite")

                def stop_after_insert(db, manifest, index, report):
                    original(db, manifest, index, report)
                    if index == 2:
                        raise error

                with patch.object(store, "_insert", stop_after_insert), self.assertRaises(type(error)):
                    start_run(path, self.plan)
                saved = inspect_run(path)
                self.assertEqual((saved["next_index"], saved["status"]), (2, status))
                self.assertIn(type(error).__name__, saved["error"])
                self.assertEqual(saved["counts"]["proposals"], 2)
                first = export_pair(path, 0)
                with self.assertRaisesRegex(ValueError, "not been committed"):
                    export_pair(path, 2)
                with patch.object(RunPlan, "evaluate", wraps=self.plan.evaluate) as evaluate:
                    done = resume_run(path)
                    self.assertEqual([args[0][0] for args in evaluate.call_args_list], list(range(2, 7)))
                self.assertEqual(done["status"], "complete")
                self.assertIsNone(done["error"])
                self.assertEqual(export_pair(path, 0), first)

    def test_process_exit_in_second_batch_recovers_atomic_checkpoint(self):
        # Bypass Python exception handling. SQLite must roll back both rows and cursor.
        code = """
import os, sys
from pathlib import Path
from orbitlab import GeneratorConfig, RunPlan, start_run, store
source = GeneratorConfig.from_json(Path("configs/demo.json").read_text())
original = store._insert
def interrupt(db, manifest, index, report):
    # Spill dirty pages so inspection really needs journal recovery.
    db.execute("PRAGMA cache_size=4")
    original(db, manifest, index, report)
    if index == 6:
        os._exit(71)
store._insert = interrupt
start_run(sys.argv[1], RunPlan(source, 8, 512, 5, batch_size=4))
"""
        result = subprocess.run([sys.executable, "-B", "-c", code, self.path],
                                cwd=ROOT, timeout=15, capture_output=True)
        self.assertEqual(result.returncode, 71, result.stderr)
        checkpoint = inspect_run(self.path)
        self.assertEqual((checkpoint["status"], checkpoint["next_index"]), ("running", 4))
        whole = self.path.with_name("whole.sqlite")
        plan = RunPlan(CONFIG, 8, 512, 5, batch_size=4)
        self.assertEqual(resume_run(self.path), start_run(whole, plan))
        for i in range(plan.count):
            self.assertEqual(export_pair(self.path, i), export_pair(whole, i))

    def test_snapshot_uses_indices_and_keeps_event_records_without_state_arrays(self):
        result = start_run(self.path, self.plan, max_batches=1)
        fixture = Path(__file__).parent / "fixtures" / "seven-proposals.json"
        expected = json.loads(fixture.read_text(encoding="utf-8"))
        self.assertEqual({k: result[k] for k in expected["paused"]}, expected["paused"])
        manifest = result["manifest"]
        self.assertEqual(manifest["seed_range"], [2, 32])
        self.assertEqual(manifest["streams"], {"scheme": "orbit-lab.indexed.v1", "parent": CONFIG.seed,
                                               "edit": CONFIG.edit_seed, "observe": CONFIG.observation_seed})
        self.assertEqual(RunPlan.from_manifest(manifest), self.plan)
        with closing(sqlite3.connect(self.path)) as db:
            self.assertEqual(db.execute("PRAGMA user_version").fetchone()[0], result["schema_version"])
            rows = db.execute("SELECT position, pair_id, family_id, report FROM proposals ORDER BY position")
            for i, pair_id, family_id, raw in rows:
                saved = json.loads(raw)
                self.assertNotIn('"states"', raw)
                self.assertEqual((pair_id, family_id), (saved["pair"]["pair_id"], saved["pair"]["family_id"]))
                comparison = self.plan.evaluate(i)
                for focus in comparison["focus"].values():
                    del focus["trace"]
                self.assertEqual(saved, comparison)
        finished = resume_run(self.path)
        self.assertEqual({k: finished[k] for k in expected["complete"]}, expected["complete"])

    def test_refuse_incompatible_runtime_even_if_complete(self):
        original = start_run(self.path, self.plan)
        for key in ("interpreter", "code"):
            current = runtime()
            if key == "interpreter":
                current[key] = "different interpreter"
            else:
                current[key]["source_sha256"] = "1" * 64
            with patch.object(store, "runtime", return_value=current), self.assertRaisesRegex(ValueError, "incompatible"):
                resume_run(self.path)
        for key, value in (("count", 8), ("max_bits", 10), ("focus_seed", 5), ("max_steps", 90)):
            with self.assertRaisesRegex(ValueError, key):
                resume_run(self.path, **{key: value})
        self.assertEqual(inspect_run(self.path), original)

    def test_reject_bad_schema_or_incomplete_checkpoint(self):
        start_run(self.path, self.plan, max_batches=1)
        with closing(sqlite3.connect(self.path)) as db:
            db.execute("PRAGMA user_version = 99")
            for action in (inspect_run, resume_run):
                with self.assertRaisesRegex(ValueError, "schema"):
                    action(self.path)
            db.execute("PRAGMA user_version = 1")
            with db:
                db.execute("DELETE FROM proposals WHERE position = 0")
        with self.assertRaisesRegex(ValueError, "checkpoint"):
            resume_run(self.path)

    def test_export_checks_stored_columns_and_reconstructed_evidence(self):
        start_run(self.path, self.plan, max_batches=1)
        with closing(sqlite3.connect(self.path)) as db:
            with db:
                db.execute("UPDATE proposals SET hit=1 WHERE position=0")
            with self.assertRaisesRegex(ValueError, "columns"):
                export_pair(self.path, 0)
            with db:
                db.execute("UPDATE proposals SET report='{}' WHERE position=0")
                db.execute("UPDATE proposals SET sha256='' WHERE position=1")
            with self.assertRaisesRegex(ValueError, "invalid stored proposal"):
                export_pair(self.path, 0)
            with self.assertRaisesRegex(ValueError, "reconstructed"):
                export_pair(self.path, 1)

    def test_duplicate_pair_ids_preserve_proposal_positions(self):
        # With only two possible constants all proposals have the same unordered ID.
        config = GeneratorConfig(1, 2, 3, 0, (0, 1), (0, 0), {"literal": 1}, ["literal"])
        plan = RunPlan(config, 4, 8, 1, batch_size=2)
        start_run(self.path, plan, max_batches=1)
        result = resume_run(self.path)
        self.assertEqual(result["counts"]["unchecked"], 4)
        proposals = [export_pair(self.path, i) for i in range(4)]
        self.assertEqual(len({p["comparison"]["pair"]["pair_id"] for p in proposals}), 1)
        self.assertEqual([replay_export(p)["index"] for p in proposals], list(range(4)))

    def test_oversize_values_survive_sqlite_json_and_replay(self):
        n = 10**5000
        plan = RunPlan((Rule("wide", n), Rule("wider", n + 1)), 1, 5, 2, small_cutoff=3)
        summary = start_run(self.path, plan)
        self.assertEqual(summary["counts"]["unresolved"], 1)
        self.assertEqual(summary["counts"]["rejected"], 0)
        export = read_json(exact_json(export_pair(self.path, 0)))
        report = export["comparison"]
        self.assertEqual(report["pair"]["child"]["expr"], n + 1)
        self.assertEqual(report["focus"]["parent"]["trace"]["states"], ["2", "1" + "0" * 5000])
        self.assertIsNone(replay_export(export)["hit"])

    def test_offline_replay_validates_versions_limits_and_original_result(self):
        example = read_json((ROOT / "wolfram/3729.export.json").read_text(encoding="utf-8"))
        self.assertIs(replay_export(example)["hit"], True)
        for options in ({"max_steps": 95}, {"max_seeds": 509}):
            with self.assertRaisesRegex(ValueError, "local"):
                replay_export(example, **options)
        example["manifest"]["grammar"] = "other"
        example["sha256"] = digest({k: v for k, v in example.items() if k != "sha256"})
        with self.assertRaisesRegex(ValueError, "manifest"):
            replay_export(example)
        for text in ['{"index":1,"index":0}', '1.0', '-0', 'Infinity', 'NaN']:
            with self.assertRaises(ValueError):
                read_json(text)
