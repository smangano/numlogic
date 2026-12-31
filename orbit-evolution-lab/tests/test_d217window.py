"""Short width windows on the nine public D2.16 practice tables only."""

import unittest
from unittest.mock import patch

from oel import d216, d216gate, d216lean, d217window as window, scanner, weighted_kernel
from oel.d216controls import rows


def plan(gap):
    return dict(kind="window", gap=gap)


class Window(unittest.TestCase):
    def test_every_miss_has_a_verifiable_width_violation(self):
        for code in sorted(d216.PRACTICE):
            table = scanner.table(rows(code))
            for gap in range(1, 5):
                with self.subTest(code=code, gap=gap):
                    result = window.search(rows(code), plan(gap))
                    summary, = result["trace"]
                    self.assertEqual(summary["gap"], gap)
                    self.assertLessEqual(summary["stacks"], 3**gap)
                    self.assertEqual(summary["outcome"], result["status"])
                    if code == 7998:
                        self.assertEqual(result["status"], "candidate")
                        self.assertEqual(result["args"], dict(gap=gap, cap=0, stacks=[[0]*gap]))
                        self.assertIsNone(summary["witness"])
                        continue
                    self.assertEqual(result["status"], "miss")
                    self.assertIsNone(result["args"])
                    w = summary["witness"]
                    self.assertGreaterEqual(w["width"], gap)
                    self.assertLess(w["x"], 1 << w["width"])
                    self.assertEqual(scanner.orbit(table, w["x"], gap)[-1], w["y"])
                    self.assertGreaterEqual(w["y"], 1 << w["width"])
                    self.assertEqual(w["y"].bit_length(), w["width"] - gap + summary["cap"])
        self.assertEqual(window.search(rows(14247), plan(4))["trace"], [dict(
            gap=4, cap=8, stacks=35, outcome="miss", witness=dict(x=153, y=3770, width=8))])

    def test_bad_requests_and_resource_exhaustion(self):
        for bad in [None, [], {}, dict(kind="price", gap=1), dict(plan(1), stacks=[]),
                    *(plan(g) for g in (None, False, True, 0, -1, 5, "1", 1.0))]:
            with self.assertRaises(ValueError):
                window.search(rows(7998), bad)
        with patch.object(window, "MAX_STACKS", 1), self.assertRaises(d216gate.ResourceLimit):
            window.search(rows(14247), plan(1))

    def test_only_bounded_integer_data_enter_the_compiler(self):
        task = dict(goal="cycles", rows=rows(7998))
        good = dict(gap=1, cap=0, stacks=[[0]])
        for bad in [None, {}, dict(good, code=7998), dict(good, cap=True), dict(good, gap=0),
                    dict(good, cap=2), *(dict(good, stacks=s) for s in (
                        [], [0], [[0, 1]], [[True]], [["0"]], [[-1]], [[3]], [[0]] * 4))]:
            with self.assertRaises(ValueError):
                window.verify(task, bad)
        with self.assertRaises(ValueError):
            window.verify(dict(task, goal="escape"), good)

    def test_independent_kernel_check(self):
        task = dict(goal="cycles", rows=rows(7998))
        args = window.search(task["rows"], plan(4))["args"]
        window.verify(task, args)

    def test_composition_only_offers_the_window_inequality(self):
        task = dict(goal="cycles", rows=rows(7998))
        args = window.search(task["rows"], plan(4))["args"]
        with weighted_kernel._workspace() as (folder, compile_module, replay):
            compile_module("SmallMachineSlow", d216lean._slow())
            compile_module("SmallMachineBound", weighted_kernel._core("SmallMachineBound"))
            compile_module("D216Bank", (d216lean._LEAN / "D216Bank.lean").read_bytes())
            compile_module("D216Task", d216lean.task_source(task).encode())
            window.compile_support(compile_module, replay, args)
            self.assertNotIn("Valid.cycles", (folder / "D217Window.lean").read_text())
            facts = (folder / "D217Facts.lean").read_text()
            self.assertIn("D217.windowBound", facts)
            self.assertNotIn("D216.accepted", facts)
            # A well-formed table that misses every required start.
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                window.compile_support(compile_module, replay, dict(args, stacks=[[0, 0, 0, 1]]))
