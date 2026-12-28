"""Unrelated reproducibility controls and synthetic pairs only."""

from ctypes import CDLL
from fractions import Fraction
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import matched
import expanded
from audit import replay
from evaluate import paired, tail
from oel.grouping_validation import INCREMENT


class MatchedTest(unittest.TestCase):
    def test_direction(self):
        self.assertEqual(tail(6, 1), Fraction(1, 16))
        self.assertEqual(tail(5, 0), Fraction(1, 32))
        self.assertEqual(tail(1, 6), Fraction(127, 128))
        self.assertEqual(tail(0, 0), 1)
        records = [dict(arm=a, seed=s, first=37 if s <= (13 if a == "score" else 8) else None)
                   for a, s in matched.RUNS]
        self.assertEqual(paired(records[::-1]), dict(score_only=5, coin_only=0, both=1, neither=10,
                                                     p_num=1, p_den=32))
        with self.assertRaises(ValueError):
            paired(records[1:])

    def test_increment(self):
        with TemporaryDirectory() as temp:
            lib = Path(temp)/"fast.so"
            src = Path(expanded.__file__).with_name("fast.cc")
            subprocess.run(["c++", "-O3", "-std=c++17", "-fPIC", "-shared", str(src), "-o", str(lib)],
                           check=True)
            engine = CDLL(str(lib))
            with patch.object(expanded, "RUNS", (("structure", 8),)):
                original = expanded.run(engine, INCREMENT, "structure", 8, attempts=256)
            score, coin = [matched.run(engine, INCREMENT, arm, 8, attempts=256)
                           for arm in matched.ARMS]
            self.assertEqual(original["log"], score["log"])
            self.assertEqual(original["winners"], score["winners"])
            self.assertNotEqual(score["log"], coin["log"])
            def fresh(row):
                return [r[2] for r in row["log"] if r[0] == "fresh"]
            self.assertEqual(fresh(score), fresh(coin))
            for r in (score, coin):
                self.assertGreater(replay(r)["replacements"], 0)
            coin["log"][16][1] = [9999]
            with self.assertRaisesRegex(ValueError, "unexpected edit schedule or parents"):
                replay(coin)
