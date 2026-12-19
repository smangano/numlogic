"""Exercise the public run, resume, inspection and portable replay commands."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parents[1]
DEMO = "configs/demo.json"
BUDGET = ("--cutoff", "32", "--small-cutoff", "8", "--deadline", "4")
RUN = ("--generate", DEMO, "--count", "5", "--batch-size", "2", *BUDGET)
WIDE = ("--cutoff", "512", "--small-cutoff", "256", "--deadline", "32", "--horizon", "96")


class RunCommandTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.folder = Path(directory.name)
        self.db = self.folder / "split run.sqlite"

    def command(self, *args, cwd=ROOT, reject=False):
        result = subprocess.run(
            [sys.executable, "-B", "-m", "orbitlab", *args],
            cwd=cwd, env=dict(os.environ, PYTHONPATH=str(ROOT)),
            capture_output=True, encoding="utf-8", timeout=15,
        )
        if reject:
            self.assertEqual((result.returncode, result.stdout), (2, ""), args)
            self.assertTrue(result.stderr.strip(), args)
            self.assertNotIn("Traceback", result.stderr)
            return result.stderr.lower()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        return result.stdout

    def report(self, *args, cwd=ROOT):
        return json.loads(self.command(*args, cwd=cwd))

    def test_split_and_uninterrupted_runs_have_identical_order_and_evidence(self):
        other = self.folder / "whole.sqlite"
        whole = self.report("run", other, *RUN)
        paused = self.report("run", self.db, *RUN, "--max-batches", "1")
        self.assertEqual((paused["status"], paused["next_index"]), ("paused", 2))
        self.assertEqual(self.report("inspect", self.db), paused)
        self.command("export", self.db, "--index", "2", reject=True)
        partial = self.report("export", self.db, "--index", "1")

        resumed = self.report("resume", self.db, "--generate", DEMO, "--deadline", "4")
        self.assertEqual((resumed["status"], resumed["next_index"]), ("complete", 5))
        self.assertEqual(resumed["counts"], whole["counts"])
        self.assertEqual(resumed["counts"]["proposals"], 5)
        self.assertEqual(resumed["counts"]["rejected"], 5)
        self.assertEqual(self.report("resume", self.db), resumed)
        self.assertEqual(self.report("inspect", self.db), resumed)
        entries = [self.report("export", self.db, "--index", str(i)) for i in range(5)]
        for i, entry in enumerate(entries):
            with self.subTest(index=i):
                self.assertEqual(entry["index"], i)
                self.assertEqual(entry, self.report("export", other, "--index", str(i)))
        self.assertEqual(entries[1], partial)
        # The last batch has just one proposal. Check its index against M03 directly.
        expected = self.report("compare", "--generate", DEMO, "--index", "4", *BUDGET)
        expected.pop("generator")
        self.assertEqual(entries[4]["comparison"], expected)

    def test_conflicts_do_not_replace_or_advance_a_run(self):
        changed = json.loads((ROOT / DEMO).read_text(encoding="utf-8"))
        changed["weights"]["x"] += 1
        config = self.folder / "changed.json"
        config.write_text(json.dumps(changed), encoding="utf-8")
        paused = self.report("run", self.db, *RUN, "--max-batches", "1")
        self.command("run", self.db, *RUN, reject=True)
        self.assertIn("deadline", self.command("resume", self.db, "--deadline", "3", reject=True))
        self.assertRegex(self.command("resume", self.db, "--generate", config, reject=True),
                         "source|generator|config|weights")
        self.assertEqual(self.report("inspect", self.db), paused)
        self.assertEqual(self.report("resume", self.db)["status"], "complete")

    def test_export_replays_without_source_files_or_database(self):
        exported = self.folder / "wide pair.json"
        with TemporaryDirectory() as work:
            db = Path(work) / "wide.sqlite"
            paths = [Path(work) / name for name in ("3729-a.json", "3729-b.json")]
            for file in paths:
                file.write_bytes((ROOT / "examples" / file.name).read_bytes())
            summary = self.report("run", db, *paths, *WIDE)
            self.command("export", db, "--index", "0", "--output", exported)
        self.assertEqual(list(self.folder.iterdir()), [exported])
        doc = json.loads(exported.read_text(encoding="utf-8"))
        self.assertEqual((doc["format"], doc["index"]), ("orbit-lab.export.v1", 0))
        self.assertEqual(doc["manifest"], summary["manifest"])
        r = doc["comparison"]
        self.assertEqual(r["format"], "orbit-lab.comparison.v1")
        a, b = r["focus"]["parent"], r["focus"]["child"]
        self.assertEqual(a["trace"]["format"], "orbit-lab.trace.v1")
        self.assertEqual(a["trace"]["states"], [str(504 << t) for t in range(97)])
        self.assertEqual((a["answer"], a["stop_reason"], a["witness"]), ("no", "horizon", None))
        self.assertEqual(b["trace"]["states"], ["504", "0"])
        self.assertEqual(b["witness"], {"kind": "descent", "tick": 1, "value": "0"})
        verified = self.report("replay", exported.name, cwd=self.folder)
        self.assertIs(verified["verified"], True)
        self.assertEqual((verified["index"], verified["pair_id"]), (0, r["pair"]["pair_id"]))
        self.assertEqual(verified["outcome"], "one_pass")
        self.assertIs(verified["hit"], True)
        self.assertEqual(summary["counts"]["hits"], 1)
        self.assertEqual(summary["counts"]["eligible"], 1)
        self.command("replay", exported.name, "--max-steps", "95", cwd=self.folder, reject=True)
        self.command("replay", exported.name, "--max-seeds", "509", cwd=self.folder, reject=True)
        self.assertEqual(list(self.folder.iterdir()), [exported])
        # Keep the seed, stop, bit length and chart shape, but change one interior state.
        a["trace"]["states"][75] = str((504 << 75) + 1)
        exported.write_text(json.dumps(doc), encoding="utf-8")
        self.assertIn("checksum", self.command("replay", exported.name, cwd=self.folder, reject=True))

    def test_replay_detects_changes_even_outside_focus(self):
        self.report("run", self.db, *RUN)
        file = self.folder / "edited.json"
        self.command("export", self.db, "--index", "0", "--output", file)
        self.assertIs(self.report("replay", file)["verified"], True)
        original = file.read_text(encoding="utf-8")
        self.command("export", self.db, "--index", "1", "--output", file, reject=True)
        self.assertEqual(file.read_text(encoding="utf-8"), original)
        for field in ("evidence", "summary", "hit"):
            with self.subTest(field=field):
                doc = json.loads(original)
                r = doc["comparison"]
                if field == "evidence":
                    r["parent"]["misses"][-1]["last_state"] = "99"
                elif field == "summary":
                    r["parent"]["passed"] += 1
                else:
                    r["hit"] = int(r["hit"])  # JSON booleans and numbers must remain distinct.
                # A consistent checksum alone cannot establish the recorded result.
                del doc["sha256"]
                payload = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode("ascii")
                doc["sha256"] = hashlib.sha256(payload).hexdigest()
                file.write_text(json.dumps(doc), encoding="utf-8")
                self.assertIn("differs", self.command("replay", file, reject=True))

    def test_invalid_requests_leave_no_database(self):
        for args in [
            ("inspect", self.db), ("resume", self.db), ("export", self.db, "--index", "0"),
            ("run", self.db, "--generate", DEMO, "--count", "0", *BUDGET),
            ("run", self.db, "--generate", DEMO, "--count", "3", "--batch-size", "0", *BUDGET),
            ("run", self.db, *RUN, "--max-batches", "0"),
            ("run", self.db, *RUN, "--max-steps", "3"),
        ]:
            with self.subTest(args=args):
                self.command(*args, reject=True)
                self.assertFalse(self.db.exists())
