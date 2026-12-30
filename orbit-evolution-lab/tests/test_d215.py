"""Regressions for the unchanged-engine audit and the proof boundaries."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d215, d215clock, d215stock as stock


ARCHIVE = d215.LAB / "examples/d2/d215"


class Stock(unittest.TestCase):
    def test_roster(self):
        schedule = list(stock.schedule())
        self.assertEqual(len(set(schedule)), 33)
        self.assertEqual(len(schedule), 33)
        for tactic in stock.TACTICS:
            for goal in stock.GOALS:
                self.assertIn((goal, "Std", tactic), schedule)
            for goal in ("price", "clock"):
                self.assertIn((goal, "D214Base", tactic), schedule)
        self.assertEqual([t for t in schedule if t[1] == "induction"], [
            ("price", "induction", "induction g <;> grind"),
            ("clock", "induction", "induction g <;> grind"),
            ("clock", "induction", "induction n <;> grind")])

    def test_errors_never_count_as_misses(self):
        def diagnose(*messages, tactic="grind"):
            return stock._diagnose([dict(data=m) for m in messages], tactic)
        self.assertEqual(diagnose("`grind` failed"), "open")
        self.assertEqual(diagnose("failed", tactic="solve_by_elim"), "open")
        self.assertEqual(diagnose("deterministic timeout", "unsolved goals"), "resource")
        self.assertEqual(diagnose("Tactic `try?` failed: +missing suggests sorry"), "open")
        for errors in ([], ["failed"], ["unknown tactic"], ["unsolved goals", "kernel error"]):
            with self.assertRaises(RuntimeError):
                diagnose(*errors)

    def test_controls_are_enforced(self):
        for verdict in ("proved", "open", "resource"):
            with patch.object(stock, "attempt", return_value=verdict):
                with self.assertRaisesRegex(RuntimeError, "control"):
                    stock.run(b"")

    def test_actual_control_kernel(self):
        self.assertEqual(stock.attempt("positive", "Std", "grind", b""), "proved")
        self.assertEqual(stock.attempt("negative", "Std", "grind", b""), "open")


class Transfer(unittest.TestCase):
    def test_freeze_and_header_checks(self):
        with TemporaryDirectory() as tmp, patch.object(d215, "LAB", Path(tmp)):
            target = Path(tmp, "oel/d214search.py")
            target.parent.mkdir()
            target.write_bytes(b"# different engine\n")
            with self.assertRaisesRegex(ValueError, "frozen source changed"):
                d215.frozen()
        with self.assertRaisesRegex(ValueError, "unexpected theorem statement"):
            d215._verify("Weak", "clock", b"theorem clock : True := by trivial", "clock")

    def test_real_kernel_replay_and_cost(self):
        tasks, cost, clock = d215.transfer()
        report = json.loads((ARCHIVE / "report.json").read_bytes())
        self.assertEqual((tasks, cost), (report["transfer"], report["cost"]))
        self.assertEqual(clock["source"], (ARCHIVE / "D215Clock.lean").read_text())
        self.assertEqual(clock["steps"], report["clock_steps"])
        self.assertEqual([t["frozen"] for t in tasks], ["proved", "unsupported"])
        self.assertEqual([t["reused_rules"] for t in tasks], [11, 0])
        self.assertEqual([t["new_rules"] for t in tasks], [0, 3])
        self.assertEqual([s["uses"] for s in clock["steps"]], [[], [1], [2]])
        self.assertEqual(d215.size("π\n\na\n".encode()), dict(lines=3, bytes=6))
        with self.assertRaisesRegex(ValueError, "unsupported"):
            d215clock.generate("other")

    def test_reject_stale_archive(self):
        files = {p.name: p.read_text() for p in ARCHIVE.iterdir()}
        with TemporaryDirectory() as tmp, patch.object(d215, "build", return_value=files):
            dest = Path(tmp, "report")
            self.assertEqual(d215.run(write=dest), d215.run(check=dest))
            with self.assertRaises(FileExistsError):
                d215.run(write=dest)
            (dest / "D215Clock.lean").write_text("changed")
            with self.assertRaisesRegex(ValueError, "replay differs"):
                d215.run(check=dest)
