"""Guards for the retrospective deadline comparison."""

from contextlib import redirect_stdout
from io import StringIO
import unittest

from tools.recount_m08 import recount, report, split_at_1000


class RecountTests(unittest.TestCase):
    def test_only_double_passes_are_scored(self):
        # A pair with two probe misses is unflagged but already a negative.
        records = [
            dict(probed=[True, True], first=[256, 511]),
            dict(probed=[True, False], first=[256, None]),
            dict(probed=[False, False], first=[None, None], number=1,
                 rules=[["shr", "x", 1], ["shr", "x", 2]]),
        ]
        output = StringIO()
        with redirect_stdout(output):
            recount(records)
        self.assertIn("shift_amount 1 0 1 0", output.getvalue())
        self.assertIn("margin64 cutoff 1 above 0 slots left 1 tied 1", output.getvalue())

    def test_interpret_only_the_long_checks_m05_actually_ran(self):
        self.assertFalse(split_at_1000(dict(persists_64=False, passes_1000=None)))
        record = dict(persists_64=True, fixed=True, passes_1000=None)
        self.assertTrue(split_at_1000(record))
        record["fixed"] = False
        with self.assertRaises(ValueError):
            split_at_1000(record)
        for passed in (False, True):
            record["passes_1000"] = passed
            self.assertEqual(split_at_1000(record), not passed)

    def test_hit_types_compete_for_one_slot_but_share_only_negatives_for_auc(self):
        rows = [dict(scores={"gap": score}, hit=label != "negative",
                     resolved=label == "resolved", split=label == "split")
                for score, label in [(3, "resolved"), (3, "split"), (1, "negative")]]
        output = StringIO()
        with redirect_stdout(output):
            report(rows, "gap")
        for label in ("resolved", "split"):
            self.assertIn(f"{label} count 1 expected 0.5 AUC 1.0", output.getvalue())
