"""Regression checks for the table-based D2.7 price bridge."""
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from oel import d27lean


EXAMPLES = Path(__file__).resolve().parents[1] / "examples/d2"
ZERO = [[0, 0]] * 6
# Emit the input bit, then discard the first emission. Code 6 + 216 + 7776.
HALVE = [[0, 0], [0, 1]] * 3
WIDTH = dict(next=[0, 0], pay=[1, 1], end=[0], gap=1)


class PriceBridge(unittest.TestCase):
    def test_legacy_exports_are_byte_identical(self):
        report = json.loads((EXAMPLES / "d27-discovery.json").read_text())
        for run in report["runs"]:
            args = run["winner"]["args"]
            expected = (EXAMPLES / f"D27{run['method'].title()}.lean").read_bytes()
            self.assertEqual(d27lean.render(args).encode(), expected)
            self.assertEqual(d27lean.render_table(report["rows"], args).encode(), expected)

    def test_kernel_replays_submitted_table(self):
        args = dict(WIDTH, gap=2)
        source = d27lean.replay_table(HALVE, args)
        self.assertEqual(source, d27lean.render_table(HALVE, args))
        for text in ("Valid 7998 2 reader credits", "run 7998 x 2",
                     "tick 7998 (tick 7998 x)", "width (run 7998 x t)",
                     "run 7998 x (t%2)", "Cycles 7998"):
            self.assertIn(text, source)

    def test_kernel_rejects_credits_from_another_table(self):
        # The zero scanner has no positive image suffix. On the copy scanner
        # the very first suffix 1 needs a positive-image bound.
        zero = d27lean.render_table(ZERO, WIDTH)
        self.assertIn("Cycles 0", zero)
        with patch.object(d27lean, "_credits", return_value=[([0], 0, 0, [-1], [])]):
            self.assertEqual(d27lean.render_table(ZERO, WIDTH), zero)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                d27lean.replay_table(HALVE, WIDTH)

    def test_changed_row_can_invalidate_the_reader(self):
        # The altered zero transition emits a one on the second wire, so
        # tick(0) = 1. The same width reader no longer proves nonincrease.
        rows = [[0, 0], [0, 0], [2, 1], [0, 0], [2, 0], [0, 0]]
        d27lean.render_table(rows, WIDTH)
        rows[0] = [1, 0]
        with self.assertRaisesRegex(ValueError, "price rises on a short input"):
            d27lean.render_table(rows, WIDTH)

    def test_reject_invalid_inputs_before_replay(self):
        with patch.object(d27lean, "_replay", side_effect=AssertionError):
            for rows in (ZERO[:-1], [[True, 0]] + ZERO[1:], [[3, 0]] + ZERO[1:],
                         [[0, 1]] * 6, tuple(ZERO)):
                with self.subTest(rows=rows), self.assertRaises(ValueError):
                    d27lean.replay_table(rows, WIDTH)
            for change in (dict(gap=3), dict(gap=True), dict(next=[0, 1]),
                           dict(pay=[0, 1]), dict(end=["sorry"]), dict(code=315)):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    d27lean.replay_table(ZERO, dict(WIDTH, **change))
