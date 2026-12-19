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

    def test_runtime_change_is_explicit_and_provenance_is_per_proposal(self):
        start = start_run(self.path, self.plan, max_batches=1)
        original = export_pair(self.path, 0)
        replacement = runtime()
        replacement["interpreter"] = "Updated Python"
        replacement["code"]["source_sha256"] = "a" * 64
        with patch.object(store, "runtime", return_value=replacement):
            with self.assertRaisesRegex(ValueError, "allow-runtime-change"):
                resume_run(self.path)
            with self.assertRaisesRegex(ValueError, "deadline"):
                resume_run(self.path, deadline=42, allow_runtime_change=True)
            self.assertEqual(inspect_run(self.path), start)
            changed = resume_run(self.path, max_batches=1, allow_runtime_change=True)
            self.assertEqual(changed["runtime_changes"], [{"start_index": 2, **replacement}])
            self.assertEqual(changed["manifest"], start["manifest"])
            self.assertEqual(resume_run(self.path, max_batches=1)["next_index"], 6)
        with self.assertRaisesRegex(ValueError, "incompatible"):
            resume_run(self.path)
        final = resume_run(self.path, allow_runtime_change=True)
        self.assertEqual([change["start_index"] for change in final["runtime_changes"]], [2, 6])
        self.assertEqual(export_pair(self.path, 0), original)
        for i in range(self.plan.count):
            doc = export_pair(self.path, i)
            expected = replacement if 2 <= i < 6 else start["manifest"]
            for field in ("interpreter", "code"):
                self.assertEqual(doc["manifest"][field], expected[field])
            self.assertTrue(replay_export(doc)["verified"])
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("UPDATE run SET runtime_changes='[]'")
        with self.assertRaisesRegex(ValueError, "runtime history checksum"):
            resume_run(self.path)

    def test_new_runtime_must_replay_previous_proposal_and_commit_a_batch(self):
        original = start_run(self.path, self.plan, max_batches=1)
        changed = {**runtime(), "interpreter": "Another Python"}
        with patch.object(store, "runtime", return_value=changed):
            with patch.object(RunPlan, "evaluate", return_value={}):
                with self.assertRaisesRegex(ValueError, "last committed"):
                    resume_run(self.path, allow_runtime_change=True)
            self.assertEqual(inspect_run(self.path), original)
            with patch.object(store, "_insert", side_effect=RuntimeError("interrupted")):
                with self.assertRaisesRegex(RuntimeError, "interrupted"):
                    resume_run(self.path, allow_runtime_change=True)
        failed = inspect_run(self.path)
        self.assertEqual((failed["next_index"], failed["runtime_changes"]), (2, []))
        self.assertEqual(resume_run(self.path)["status"], "complete")

    def test_database_publication_never_replaces_an_existing_file(self):
        with patch.object(store, "_initialize", side_effect=RuntimeError("initialization failed")):
            with self.assertRaisesRegex(RuntimeError, "initialization failed"):
                start_run(self.path, self.plan)
        self.assertFalse(self.path.exists())
        initialize = store._initialize

        def create_competing_target(db, manifest):
            initialize(db, manifest)
            self.path.write_bytes(b"existing contents")

        with patch.object(store, "_initialize", create_competing_target), self.assertRaises(FileExistsError):
            start_run(self.path, self.plan)
        self.assertEqual(self.path.read_bytes(), b"existing contents")
        self.assertEqual(list(self.path.parent.iterdir()), [self.path])
        other = self.path.with_name("empty.sqlite")
        other.touch()
        with self.assertRaisesRegex(ValueError, "schema 0.*fresh filename"):
            resume_run(other)

    def test_legacy_database_upgrade_preserves_original_checksum_and_manifest(self):
        # Recreate the v1 run row and old budget keys. The proposal layout is unchanged.
        manifest = self.plan.manifest()
        manifest["interpreter"] = "Earlier Python"
        del manifest["budgets"]["evidence_limit"], manifest["budgets"]["stop_on_reject"]
        with closing(sqlite3.connect(self.path)) as db, db:
            store._initialize(db, manifest)
            db.execute("PRAGMA user_version = 1")
            db.execute("ALTER TABLE run RENAME TO new_run")
            db.execute("""CREATE TABLE run AS
                       SELECT id, manifest, sha256, next_index, status, error FROM new_run""")
            db.execute("DROP TABLE new_run")
            for i in range(2):
                store._insert(db, manifest, i, self.plan.evaluate(i))
            db.execute("UPDATE run SET next_index=2, status='paused'")
        previous = export_pair(self.path, 1)
        self.assertEqual(inspect_run(self.path)["schema_version"], 1)
        with self.assertRaisesRegex(ValueError, "interpreter"):
            resume_run(self.path)
        self.assertEqual(inspect_run(self.path)["schema_version"], 1)
        done = resume_run(self.path, allow_runtime_change=True)
        self.assertEqual(done["schema_version"], 2)
        self.assertEqual(done["manifest"], manifest)
        self.assertEqual(done["runtime_changes"][0]["start_index"], 2)
        self.assertEqual(export_pair(self.path, 1), previous)
        self.assertTrue(replay_export(export_pair(self.path, 6))["verified"])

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
