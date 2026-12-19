"""Check the pinned scripts independently of the new compatibility sampler."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from orbitlab import historical_reference as reference


ORACLE = Path(reference.__file__).resolve()
LAB = ORACLE.parents[1]


def run_reference(*args, script=ORACLE):
    with TemporaryDirectory() as cwd:
        return subprocess.run([sys.executable, "-B", "-I", str(script), *args],
                              capture_output=True, encoding="utf-8", cwd=cwd, timeout=30)


class HistoricalReferenceTests(unittest.TestCase):
    def test_prefix_and_draws(self):
        result = run_reference("128")
        self.assertEqual(result.returncode, 0, result.stderr)
        *rows, draws = map(json.loads, result.stdout.splitlines())
        self.assertEqual([r["number"] for r in rows], list(range(1, 129)))
        self.assertEqual(rows[-1]["proposal"], 781)
        hit, = (r for r in rows if r["first"].count(None) == 1)
        self.assertEqual((hit["number"], hit["proposal"], hit["parent_index"]), (24, 123, 1))
        self.assertEqual(hit["first"], [3641, None])
        self.assertEqual(hit["probed"], [True, False])
        self.assertIsNone(hit["fates"])
        self.assertEqual(draws["small"][:3], [13, 11, 103])
        self.assertEqual(draws["probe"][:3], [3319, 3559, 3511])
        self.assertEqual([len(set(draws[k])) for k in ("small", "probe", "special")], [64, 64, 24])

    def test_single_pair_keeps_the_original_edit_direction_and_long_history(self):
        result = run_reference("--pair", "3729")
        self.assertEqual(result.returncode, 0, result.stderr)
        row = json.loads(result.stdout)
        self.assertEqual((row["number"], row["proposal"], row["parent_index"]), (3729, 25823, 0))
        for expr, side in zip(row["rules"], ("b", "a")):
            source = LAB / "examples" / f"3729-{side}.json"
            self.assertEqual(expr, json.loads(source.read_text(encoding="utf-8"))["expr"])
        self.assertEqual(row["first"], [None, 504])
        self.assertEqual(row["probed"], [False, False])
        self.assertTrue(row["persists_64"])
        self.assertFalse(row["fixed"])
        self.assertFalse(row["passes_1000"])
        self.assertEqual(len(row["fates"]), 9)
        self.assertEqual(row["fates"][0], [504, "exceeds 2^4000 by step 3992"])

    def test_changed_script_rejected_before_replay(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            script = root / "orbit-lab" / "orbitlab" / ORACLE.name
            script.parent.mkdir(parents=True)
            shutil.copyfile(ORACLE, script)
            for path in reference.PINS:
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                source = (LAB.parent / path).read_text(encoding="utf-8")
                (root / path).write_bytes(source.replace("\n", "\r\n").encode())
            self.assertEqual(run_reference("--pair", "1", script=script).returncode, 0)
            changed = "claude/review/checks/feedback_survivors.py"
            (root / changed).write_text("raise RuntimeError()", encoding="utf-8")
            result = run_reference("--pair", "1", script=script)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertEqual(result.stderr.strip(), f"historical source has changed: {changed}")

    def test_rejects_other_counts_and_out_of_range_pairs(self):
        for args in [("129",), ("--pair", "0"), ("--pair", "20001"), ("128", "--pair", "1")]:
            with self.subTest(args=args):
                result = run_reference(*args)
                self.assertEqual((result.returncode, result.stdout), (2, ""))
