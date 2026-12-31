"""Independent D2.22d solver replay, including deliberately false claims."""
import shutil
import subprocess
import unittest
from unittest.mock import patch

from oel import d222dsmt as smt


ROWS = [[1, 0], [2, 0], [2, 1], [1, 1], [2, 0], [0, 1]]  # 13814
CORE = dict(next=[0, 1, 0, 0], samples=[[4, 8], [4, 10], [75, 8], [4, 9]])
TRIVIAL = dict(next=[0, 1, 0, 0], samples=[[4, 8]])


class Replay(unittest.TestCase):
    def test_digit_order_and_termination(self):
        # 6 is read as 0,1,1. Final fee is for state 0.
        d = CORE['next']
        self.assertEqual(smt._coefficients(d, 6), [1, 1, 0, 1, 1, 0])
        self.assertEqual(smt._coefficients(d, 1), [0, 1, 0, 0, 0, 1])
        self.assertEqual(smt._coefficients(d, 0), [0, 0, 0, 0, 1, 0])

    def test_invalid_evidence(self):
        for change in (dict(next=[]), dict(next=[1, 0]), dict(next=[0, True]),
                       dict(samples=[]), dict(samples=[[0, 7]]), dict(samples=[[0, 129]]),
                       dict(samples=[[-1, 8]]), dict(samples=[[1 << 256, 8]])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                smt.verify(ROWS, [dict(CORE, **change)])

    def test_undecided_never_counts(self):
        for output in ('unknown', 'unsat\nsat', '', '(error)'):
            run = subprocess.CompletedProcess(['z3'], 0, stdout=output, stderr='')
            with patch.object(subprocess, 'run', return_value=run), self.assertRaises(RuntimeError):
                smt.verify(ROWS, [CORE])
        for error in (FileNotFoundError(), subprocess.TimeoutExpired(['z3'], 30)):
            with patch.object(subprocess, 'run', side_effect=error), self.assertRaises(RuntimeError):
                smt.verify(ROWS, [CORE])

    @unittest.skipUnless(shutil.which('z3'), 'SMT replay requires Z3')
    def test_unsat_and_independent_sat(self):
        self.assertEqual(smt.verify(ROWS, [CORE, CORE]), 2)
        # The second problem has a solution, despite the preceding UNSAT.
        with self.assertRaisesRegex(ValueError, 'reader 1 admits'):
            smt.verify(ROWS, [CORE, TRIVIAL])
        # Every input goes to zero. On an all-zero orbit ties are allowed.
        with self.assertRaisesRegex(ValueError, 'reader 0 admits'):
            smt.verify([[0, 0]] * 6, [dict(next=[0, 0], samples=[[0, 8]])])

    @unittest.skipUnless(shutil.which('z3'), 'SMT replay requires Z3')
    def test_same_horizon_controls(self):
        # 13820 reader 106. On input 3 at eight, direct is impossible,
        # although a fit to the sliding-window inequality exists.
        from oel import d222d
        rows = d222d.tasks()[13820]
        control = dict(next=[1, 1, 0, 2, 1, 0], samples=[[3, 8]])
        self.assertEqual(smt.verify(rows, [control], direct=True), 1)
        with self.assertRaisesRegex(ValueError, 'admits a fit'):
            smt.verify(rows, [control])
        with self.assertRaisesRegex(ValueError, 'invalid D2.22d sample'):
            smt.verify(rows, [control], m=7, direct=True)
