"""D2.9. Regression and adversarial checks on memory certificates."""
from copy import deepcopy
from itertools import combinations
import unittest
from unittest.mock import patch

import d2
from oel import d29, d29lean, d29verify, scanner
from oel.__main__ import read


class Routes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = d2.EXAMPLES / "d29-routes.json"
        cls.report = read(cls.path)
        cls.data = d29verify.observations()

    def test_panel(self):
        self.assertEqual(d29.encode(self.report), self.path.read_text())
        self.assertEqual(d29.verify(self.report),
                         dict(seeds=65535, graphs=286, route=84, clock=99, replayed=False))
        top = self.report["cases"][-1]
        self.assertEqual(top["counts"], [2327, 15005, 48203, 0])
        self.assertEqual([top[m]["upper"] for m in d29.MODES], [84, 100])
        self.assertEqual([c["route"] for c in top["cuts"]],
                         [1,2,3,5,7,10,14,20,23,20,17,11,8,7,4,2])
        for case in self.report["cases"]:
            for cut in case["cuts"]:
                self.assertEqual(cut["routeProof"], cut["clockProof"])
        self.assertEqual(d29lean.render(self.report, self.data),
                         (d2.EXAMPLES / "D29Routes.lean").read_text())

    def test_first_hit_repeat_timeout(self):
        rows = self.report["rows"]
        tick = lambda x: scanner.tick(rows, x)
        self.assertEqual(scanner.orbit(rows, 6, 4), [6, 14, 2, 0, 1])
        self.assertEqual(scanner.orbit(rows, 7, 2), [7, 1, 0])
        self.assertEqual(d29.observe(tick, 6, cap=3), (2, 3))
        self.assertEqual(d29.observe(tick, 6, cap=2), (0, 2))
        self.assertEqual(d29.observe(tick, 23), (3, 3))
        with self.assertRaises(ValueError):
            d29.observe(tick, 0)

    def test_different_length_pitfall(self):
        # The same continuation 1 completes the empty prefix, 0, 1 to 1, 2, 3.
        # 1 and 2 have different exits but equal times. 1 and 3 have the
        # same exit but different phases. The first clock witness for 1 vs
        # 2's prefixes needs h=5.
        self.assertEqual(self.data[1:4], [(1, 1), (2, 1), (1, 3)])
        for mode, prefix, h in (("separator", (1, 0), 1), ("clock", (1, 0), 5),
                                ("clock", (1, 1), 1)):
            facts = d29lean.witnesses([(0, 0), prefix], self.data, mode)
            self.assertEqual([r[2][0][0] for r in facts], [h, h])
        with self.assertRaises(ValueError):
            d29lean.witnesses([(0, 0), (1, 0)], self.data[:4], "clock")

    def test_blanks_are_wildcards(self):
        self.assertEqual(d29.conflict((0, 2, 0), (4, 0, 0)), 0)
        self.assertEqual(d29.conflict((0, 2, 0), (0, 0, 6)), 2)
        data = [(0, 0)]*8
        data[2:6] = [(1, 1), (3, 2), (0, 1024), (2, 3)]
        for mode in d29.MODES:
            rows = d29.profiles(data, 3, 1, mode)
            self.assertEqual(d29.graph(rows), [0, 0])

    def test_small_graph_against_all_subsets(self):
        for mode in d29.MODES:
            rows = d29.profiles(self.data, 10, 3, mode)
            edges = d29.graph(rows)
            size = max(k for k in range(len(rows)+1)
                       for subset in combinations(range(len(rows)), k)
                       if all(edges[i] & (1 << j) for i, j in combinations(subset, 2)))
            proof, colors = d29.bounds(rows)
            self.assertEqual(len(proof["prefixes"]), size)
            d29verify.check_coloring(self.data, 10, mode, 3, proof, colors)
            with self.assertRaises(ValueError):
                d29verify.check_coloring(self.data, 10, mode, 3, proof, [colors[0]]*len(colors))
            with patch.object(d29, "BRANCHES", 0):
                partial, _ = d29.bounds(rows)
                self.assertLessEqual(len(partial["prefixes"]), size)
                self.assertGreaterEqual(partial["upper"], size)

    def test_reject_changed_evidence_before_lean(self):
        with patch.object(d29verify, "observations", return_value=self.data), \
                patch.object(d29lean, "replay", side_effect=AssertionError):
            for field, value in (("prefixes", [[0, 0], [0, 0]]), ("prefixes", [[2, 4]]),
                                 ("prefixes", [[False, 0]]), ("upper", 83)):
                report = deepcopy(self.report)
                report["cases"][-1]["route"][field] = value
                with self.assertRaises(ValueError):
                    d29.verify(report, export=True)
            report = deepcopy(self.report)
            report["cases"][0]["counts"][0] += 1
            with self.assertRaises(ValueError):
                d29.verify(report, export=True)
