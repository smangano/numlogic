"""Export, replay and notebook compatibility for the M07 cases."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from orbitlab.explanations import HISTORY, explain, verify
from orbitlab.witness_markdown import markdown


LAB = Path(__file__).resolve().parents[1]
WITNESSES = LAB / "wolfram" / "witnesses"


def command(*args):
    return subprocess.run([sys.executable, "-B", "-m", "orbitlab", "explain", *args],
                          cwd=LAB, capture_output=True, encoding="utf-8", timeout=30)


class WitnessExportTests(unittest.TestCase):
    def test_export_and_verify_each_offline_witness(self):
        with TemporaryDirectory() as tmp:
            for number in (15043, 5638, 16813, 3533, 3729):
                with self.subTest(number=number):
                    folder = Path(tmp) / f"pair {number}"
                    result = command("--pair", str(number), "--output", folder)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    path = folder / "witness.json"
                    self.assertEqual(path.read_bytes(), (WITNESSES / f"{number}.json").read_bytes())
                    doc = json.loads(path.read_text(encoding="utf-8"))
                    report = (folder / "report.md").read_text(encoding="utf-8")
                    self.assertEqual(report, markdown(doc))
                    self.assertIn(doc["replay"], report)
                    self.assertIn(str(doc["pair"]["edit"]["path"]), report)
                    check = command("--verify", path)
                    self.assertEqual(check.returncode, 0, check.stderr)
                    self.assertEqual(json.loads(check.stdout), {"verified": True, "number": number})

    def test_check_accepts_changed_prose_but_strict_replay_requires_exact_record(self):
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "other version.json"
            doc = explain(3533)
            doc["traces"][1]["proof"]["argument"] = ["Different wording"]
            file.write_text(json.dumps(doc), encoding="utf-8")
            check = command("--check", file)
            self.assertEqual(check.returncode, 0, check.stderr)
            self.assertEqual(json.loads(check.stdout)["growth_checks"], ["checked_blocks"])
            for extra in (("--verify", file), ("--check", file, "--no-proof"),
                          ("--verify", file, "--check", file)):
                self.assertEqual(command(*extra).returncode, 2)

    def test_markdown_explains_individual_events_and_sweep(self):
        result = command("--pair", "15043")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, markdown(explain(15043)))
        for text in ("187735 → 1466", "tick 0", "period 8", "10110111010", "x >> 5", "x >> 6"):
            self.assertIn(text, result.stdout)
        self.assertIn("first descent reaches 0 at tick 86", markdown(explain(5638)))
        later = markdown(explain(16813))
        self.assertIn("seed 4009 still misses", later)
        self.assertIn("166 at tick 33", later)
        self.assertIn("1447 at tick 78", later)

    def test_no_proof_keeps_exact_states_and_removes_support(self):
        for number in (3729, 3533):
            original = explain(number)
            proof = original["traces"][1]["proof"]
            self.assertIn(proof["source"], markdown(original))
            result = command("--pair", str(number), "--no-proof")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Crossing the width limit", result.stdout)
            self.assertIn("--no-proof", result.stdout)
            self.assertNotIn(proof["source"], result.stdout)
            self.assertNotIn("unbounded", result.stdout)
            self.assertIn("x ^ x" if number == 3729 else "6 ^ x", result.stdout)

    def test_changed_records_and_bad_arguments_fail_before_publication(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "changed.json"
            data = explain(15043)
            data["traces"][0]["cycle"]["period"] += 1
            path.write_text(json.dumps(data), encoding="utf-8")
            output = Path(tmp) / "case"
            for args in (("--verify", path), ("--verify", path, "--no-proof"),
                         ("--verify", path, "--output", output), ("--pair", "1", "--output", output),
                         ("--pair", "15043", "--output", tmp)):
                with self.subTest(args=args):
                    result = command(*args)
                    self.assertEqual((result.returncode, result.stdout), (2, ""))
                    self.assertNotIn("Traceback", result.stderr)
                    self.assertEqual(list(Path(tmp).iterdir()), [path])

    def test_every_saved_pair_matches_the_original_sweeps(self):
        rows = json.loads(HISTORY.read_text(encoding="utf-8"))["rows"]
        self.assertEqual(len(rows), 82)
        for row in rows:
            with self.subTest(number=row["number"]):
                doc = explain(row["number"])
                self.assertTrue(verify(doc))
                self.assertEqual(doc["pair"], row["comparison"]["pair"])
                early, later, last = doc["sweeps"]
                for side in ("parent", "child"):
                    first = row["comparison"][side]["minimum_failure"]
                    self.assertEqual(early[side], None if first is None else int(first))
                if row["hit"]:
                    self.assertEqual(row["persists_64"], any(later[s] for s in ("parent", "child")))
                if row["followup"]:
                    self.assertEqual(row["followup"]["passes_1000"],
                                     last["parent"] is None and last["child"] is None)
