"""D2.10 checks against the old panel and direct forward trajectories."""
from copy import deepcopy
from itertools import combinations
from unittest.mock import patch
import unittest

import d2
from oel import d28, d29, d29verify, d210, scanner
from oel.__main__ import read


class Continuations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = d2.EXAMPLES / "d210-continuations.json"
        cls.report = read(cls.path)
        cls.data = d29verify.observations()
        cls.panel = read(d210.PANEL)

    def test_saved_audit(self):
        self.assertEqual(d210.encode(self.report), self.path.read_text())
        self.assertEqual(d210.verify(self.report), dict(widths=13, zeroPairs=120, route=167, clock=146))
        top = self.report["cases"][-1]
        for mode, expected in (("route", (3486, 113, 88, 56, 101)),
                               ("clock", (4851, 103, 78, 49, 105))):
            row = top[mode]
            forced = [b for h, a, b in row["first"] if b]
            self.assertEqual((row["pairs"], row["reused"], row["cores"], len(forced), sum(forced)), expected)
        changed = deepcopy(self.report)
        changed["cases"][-1]["route"]["first"][0][1] += 1
        with self.assertRaises(ValueError):
            d210.verify(changed)

    def test_all_mixed_pairs_against_bit_masks(self):
        # Unlike the sequential scan in d210, form all possible endings simultaneously.
        for src, case in zip(self.panel["cases"], self.report["cases"]):
            n = src["width"]
            for mode in d210.MODES:
                prefixes = src[mode]["prefixes"]
                masks = {v: m for k in {k for k, p in prefixes}
                         for m, v in d29.profiles(self.data, n, k, mode).items()}
                hist = {}
                for a, b in combinations(prefixes, 2):
                    hits = d29.conflict(masks[tuple(a)], masks[tuple(b)])
                    self.assertTrue(hits)
                    h = (hits & -hits).bit_length() - 1
                    counts = hist.setdefault(h, [0, 0])
                    counts[0] += 1
                    counts[1] += int(hits.bit_count() == 1)
                self.assertEqual(case[mode]["first"], [[h, *hist[h]] for h in sorted(hist)])

    def test_zero_gaps_and_limited_window(self):
        self.assertEqual(self.report["cases"][-1]["zeros"], d210.zeros(self.data, 16))
        for mode, expected in (("route", [1,5,3,17,3,9,1,9,19,41,11,1,7,None,None]),
                               ("clock", [5,3,3,3,3,9,17,9,19,17,2,1,None,None,None])):
            self.assertEqual([next(d210.endings(self.data, 16, (0,0), (gap,0), mode), None)
                              for gap in range(1,16)], expected)
        self.assertIn([6,12,1,0,0], self.report["cases"][-1]["zeros"])
        with patch.object(d29verify, "observations", return_value=self.data):
            self.assertEqual(d210.example(6, 14)["status"], "no_witness_in_panel")
            lifted = d210.example(6, 6)
        self.assertEqual(lifted["ending"], 85)
        self.assertEqual([(p["start"], p["atDelay"], p["route"], p["ticks"])
                          for p in lifted["paths"]], [(5440,9,1,13), (348160,576,2,20)])

    def test_inverse_and_padding(self):
        scan = scanner.table(d28.decode(1494))
        for y in range(512):
            x = d210.inverse(y)
            self.assertEqual(2*scanner.tick(scan, x) + x%2, y)
        for bad in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                d210.inverse(bad)
        with self.assertRaises(ValueError):
            d210.lift(0, 0)
        with self.assertRaises(ValueError):
            d210.example(-1, 1)

    def test_both_parities_of_the_start_position(self):
        with patch.object(d29verify, "observations", return_value=self.data):
            for mode, count in (("route", 13), ("clock", 12)):
                for gap in range(1, count+1):
                    for k in (0, 1, 6, 7):
                        r = d210.example(k, gap, mode)
                        a, b = r["paths"]
                        self.assertEqual(r["delay"], k+k%2)
                        self.assertEqual(b["start"], a["start"] << gap)
                        self.assertEqual(a["start"], r["ending"] << k)
                        for path in (a,b):
                            self.assertNotIn(0, path["path"][:-1])
                            self.assertEqual(path["path"][-1], 0)
                            self.assertTrue(all(d29verify._tick(x) == y
                                                for x,y in zip(path["path"],path["path"][1:])))
                        field = "route" if mode == "route" else "phase"
                        self.assertNotEqual(a[field], b[field])
