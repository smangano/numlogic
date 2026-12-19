"""End-to-end prefix, standalone diagnostics and evidence for the fixed sample."""

from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orbitlab import Rule, historical
from orbitlab.__main__ import main
from orbitlab.historical_evidence import follow_up
from orbitlab.historical_sample import _edits


LAB = Path(__file__).resolve().parents[1]


class HistoricalTests(unittest.TestCase):
    def command(self, *args, reject=False):
        result = subprocess.run([sys.executable, "-B", "-m", "orbitlab", "historical", *args],
                                cwd=LAB, capture_output=True, encoding="utf-8", timeout=30)
        if reject:
            self.assertEqual((result.returncode, result.stdout), (2, ""))
            self.assertNotIn("Traceback", result.stderr)
            return result.stderr
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        return json.loads(result.stdout)

    def test_prefix_rejects_training_and_keeps_generation_order(self):
        with TemporaryDirectory() as directory:
            summary = Path(directory) / "quick run.json"
            pairs = Path(directory) / "pairs.jsonl"
            status = self.command("--quick", "--output", summary, "--records", pairs)
            data = json.loads(summary.read_text(encoding="utf-8"))
            raw = pairs.read_bytes()
            self.assertIn("new file", self.command("--quick", "--output", summary, reject=True))
            self.assertEqual(json.loads(summary.read_text(encoding="utf-8")), data)
        self.assertIs(status["verified"], True)
        self.assertEqual(status["quick"], dict(eligible=128, proposals=781, hits=1,
                                               threshold=8, feasible=False))
        self.assertEqual(data["manifest"]["profile"], "feedback-1219")
        self.assertEqual(data["quick"], status["quick"])
        self.assertEqual(data["counts"]["flagged_hits"], 1)
        self.assertEqual(data["rejections"], dict(parent=583, child=66, duplicate=4))
        self.assertEqual(data["records_sha256"], hashlib.sha256(raw).hexdigest())
        rows = list(map(json.loads, raw.splitlines()))
        self.assertEqual([r["number"] for r in rows], list(range(1, 129)))
        self.assertEqual(len({tuple(sorted(map(json.dumps, r["rules"]))) for r in rows}), 128)
        hit, = data["rows"]
        self.assertEqual((hit["number"], hit["proposal"]), (24, 123))
        self.assertEqual(rows[23]["first"], [None, 3641])
        self.assertEqual(hit["comparison"]["child"]["minimum_failure"], "3641")
        self.assertEqual(data["probes"]["small"][:3], [13, 11, 103])
        self.assertEqual(len(set(data["probes"]["special"])), 24)

    def test_first_difference_preserves_both_inputs_and_replay_command(self):
        # Corrupt only the first failing seed. Totals and identities still agree.
        lines = list(historical._reference(128, False))
        for n in [24, 25]:
            changed = json.loads(lines[n - 1])
            changed["first"][0] = 3642
            lines[n - 1] = json.dumps(changed)
        with (patch.object(historical, "_reference", return_value=iter(lines)),
              patch.object(sys, "argv", ["orbitlab", "historical", "--quick"]),
              redirect_stdout(io.StringIO()) as out):
            self.assertEqual(main(), 1)
        error = json.loads(out.getvalue())
        self.assertEqual((error["stage"], error["number"]), ("pair", 24))
        self.assertEqual(error["driver"]["first"], [None, 3641])
        self.assertEqual(error["reference"]["first"], [None, 3642])
        self.assertEqual(error["driver"]["rules"], error["reference"]["rules"])
        self.assertTrue(error["replay"].endswith("--pair 24"))
        rerun = self.command("--pair", "24")
        self.assertEqual(rerun["driver"], error["driver"])
        self.assertEqual(rerun["driver"], rerun["reference"])

    def test_selected_growth_case(self):
        result = self.command("--pair", "3729")
        self.assertTrue(result["verified"])
        self.assertEqual(result["driver"], result["reference"])
        row = result["row"]
        self.assertEqual(row["proposal"], 25823)
        left, right = (row["comparison"]["focus"][side] for side in ("parent", "child"))
        self.assertEqual(left["trace"]["states"], ["504", "0"])
        self.assertEqual(right["trace"]["states"][:3], ["504", "1008", "2016"])
        self.assertEqual(row["followup"]["kind"], "growth")
        self.assertIn("#why-504", row["followup"]["growth_argument"]["source"])
        self.assertFalse(row["followup"]["passes_1000"])

    def test_cap_alone_is_inconclusive_even_with_matching_number_and_seed(self):
        fates, summary = follow_up(3729, Rule("different tree", ["shl", "x", 7]), [504])
        self.assertEqual(len(fates), 1)
        self.assertEqual(summary["observations"], {"bit_limit": 1})
        self.assertIsNone(summary["growth_argument"])
        self.assertEqual(summary["kind"], "inconclusive")

    def test_edit_order_before_random_choice(self):
        self.assertEqual(list(_edits(("shr", 1, 6))),
                         [("shl", 1, 6), ("shr", 1, 5), ("shr", 1, 7), ("shr", 2, 6)])
        self.assertEqual(list(_edits(("parity", 7, 1))), [("parity", 6, 1), ("parity", 7, 2)])

    def test_argument_bounds(self):
        for args in [(), ("--quick", "--full"), ("--pair", "0"), ("--pair", "20001"),
                     ("--quick", "--output", "x", "--records", "x")]:
            with self.subTest(args=args):
                self.assertTrue(self.command(*args, reject=True))
