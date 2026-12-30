"""Regression checks for fitting fixed M14 readers. No reader search."""
import json
from pathlib import Path
import shutil
import subprocess
import unittest
from unittest.mock import patch

from oel import d213fit, priced


TOGGLE = [[1, 0], [2, 0], [2, 1], [2, 1], [2, 0], [2, 0]]
LATE = [[0, 0], [1, 0], [2, 0], [1, 0], [0, 1], [1, 0]]


class FitterTests(unittest.TestCase):
    def test_validate_before_screen(self):
        for shape in ((), (0,), (0, 1), (False, 0), (0,)*18):
            with self.assertRaises(ValueError):
                d213fit.fit(TOGGLE, shape, 1)
        for gap in (0, True, 3):
            with self.assertRaises(ValueError):
                d213fit.fit(TOGGLE, (0, 0), gap)
        with self.assertRaises(ValueError):
            d213fit.fit([[0, 1]]*6, (0, 0), 1)

    def test_exact_dominance_saves_solver_call(self):
        # Zero maps to one. The single state forces the same end charge.
        with patch.object(d213fit, "_z3", side_effect=AssertionError):
            self.assertIsNone(d213fit.fit(TOGGLE, (0, 0), 1))

    def test_solver_errors_do_not_mean_infeasible(self):
        for status, stdout in ((0, "unknown"), (1, "unsat")):
            result = subprocess.CompletedProcess([], status, stdout, "")
            with patch("subprocess.run", return_value=result), self.assertRaises(RuntimeError):
                d213fit.fit(TOGGLE, (0, 0), 2)
        with patch.object(d213fit, "_z3", side_effect=["sat", "sat\n((c0 1))"]), \
                self.assertRaises(RuntimeError):
            d213fit.fit(TOGGLE, (0, 0), 2)

    def test_bad_model_fails_all_input_replay(self):
        bogus = "sat\n((c0 1) (c1 1) (c2 1) (c3 1) (c4 0) (c5 0))"
        with patch.object(d213fit, "_z3", side_effect=["sat", bogus]), \
                self.assertRaisesRegex(ValueError, "price rises"):
            d213fit.fit(TOGGLE, (1, 1, 1, 1), 1)


@unittest.skipUnless(shutil.which("z3"), "Z3 is needed for a fresh fit")
class FitterSolverTests(unittest.TestCase):
    def test_gap_and_end_fees(self):
        # A distinct state after reading a one permits an initial fee.
        shape = (1, 1, 1, 1)
        self.assertEqual(d213fit.fit(TOGGLE, shape, 1),
                         dict(next=list(shape), pay=[1]*4, end=[1, 0], gap=1))
        self.assertEqual(d213fit.fit(TOGGLE, (0,)*16, 2),
                         dict(next=[0]*16, pay=[1]*16, end=[0]*8, gap=2))

    def test_graph_unsat_even_without_sample_dominance(self):
        # LATE doubles powers of two. The end states alternate on each gain.
        with patch.object(d213fit, "_z3", wraps=d213fit._z3) as solve:
            self.assertIsNone(d213fit.fit(LATE, (1, 1, 0, 0), 1))
            solve.assert_called_once()

    def test_known_reader_lexicographic_tie(self):
        path = Path(__file__).resolve().parents[1] / "examples/m14/315.json"
        claim = json.loads(path.read_text())["candidate"]
        old = claim["args"]
        with patch.object(priced, "check", wraps=priced.check) as check:
            fitted = d213fit.fit(claim["rows"], tuple(old["next"]), 2)
            check.assert_called_once()
        self.assertEqual(fitted["pay"], [1, 1, 2, 3, 1, 1, 2, 1, 1, 3])
        self.assertEqual(fitted["end"], [0, 0, 1, 0, 0])
        self.assertEqual(sum(fitted["pay"] + fitted["end"]), sum(old["pay"] + old["end"]))
        self.assertLess(fitted["pay"], old["pay"])


if __name__ == "__main__":
    unittest.main()
