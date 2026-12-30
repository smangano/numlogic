"""Boundaries of the D2.7 history regressions and fresh all-word replay."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from oel import d24lang as lang, d24search, d25c, d27history as history

REPORT = Path(__file__).resolve().parents[1] / "examples/d2/d27-history.json"


class History(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(REPORT.read_text())

    def test_regeneration_and_table_only_search(self):
        self.assertEqual(history.verify(self.report)["summary"],
                         dict(machines=2, old_helpers=16, backward_depth=3, tried=27))
        self.assertEqual(len(list(history._updates())), 36)
        for row in self.report["cases"]:
            task = dict(row["task"], name="unseen")
            with patch.object(history, "_fixtures", side_effect=AssertionError):
                found, tried = history.solve(task)
            self.assertEqual((found, tried), (row["reference"], row["tried"]))
            self.assertEqual(row["visible_control"], [-1, 3, 2, 0, 0, 0])
            self.assertNotIn(tuple(row["visible_control"]), d25c.atoms(False))
            self.assertTrue(all(tuple(c) in d25c.atoms(True) for c in found["clauses"]))
            broken = deepcopy(task)
            broken["rows"][0][2][2] = -1
            self.assertIsNone(history.solve(broken))  # 0 already violates the goal.

    def test_state_before_read_and_collision(self):
        for row in self.report["cases"]:
            task = row["task"]
            m, *c = row["reference"]["aux"]
            first, second = row["collision"]
            self.assertEqual(first["point"][:3], second["point"][:3])
            self.assertNotEqual(first["point"][3], second["point"][3])
            for sample in (first, second):
                path = lang.trace(task, sample["word"])
                h = 0
                for p, b in zip(path, sample["word"]):
                    h = m*h+c[2*p[0]+b]
                self.assertEqual(path[-1][:3]+[h], sample["point"])

    def test_old_grammar_and_actual_backward_paths(self):
        self.assertEqual((len(d25c.atoms(False)), len(d25c.atoms(True))), (528, 1650))
        for row in self.report["cases"]:
            task = row["task"]
            self.assertEqual([tuple(w["aux"]) for w in row["obstruction"]], d24search.AUX)
            for w in row["obstruction"]:
                p, aux = w["point"], w["aux"]
                visits = [lang.trace(task, list(bits), aux)[-1] for n in range(6)
                          for bits in product((0, 1), repeat=n)]
                for a in d25c.atoms(True):
                    if not d25c._atom(a, p):
                        self.assertTrue(any(not d25c._atom(a, q) for q in visits))
                # Check literal preimages by execution, independently of directions.
                for n in range(4):
                    for bits in product((0, 1), repeat=n):
                        q = p
                        for bit in bits:
                            q = lang.advance(task, aux, q, bit)
                        self.assertLessEqual(q[1], q[2])
                q = p
                for bit in w["word"]:
                    q = lang.advance(task, aux, q, bit)
                self.assertGreater(q[1], q[2])

    def test_corruptions(self):
        for key in ("obstruction", "collision", "backward", "reference", "visible_control"):
            altered = deepcopy(self.report)
            altered["cases"][0][key] = []
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "reconstruction"):
                history.verify(altered)
        for row in self.report["cases"]:
            task, ref = row["task"], row["reference"]
            # Every single increment flip violates preservation at L = R = H = 0.
            for i in range(4):
                bad = ref["aux"][:]
                bad[1+i] ^= 1
                p = [i//2, 0, 0, 0]
                q = history.advance(task, bad, p, i % 2)
                self.assertTrue(lang.holds(ref["clauses"], p))
                self.assertFalse(lang.holds(ref["clauses"], q))
                self.assertFalse(history._closed(task, bad, ref["clauses"]))

    def test_lean_and_rejected_update(self):
        cases = self.report["cases"]
        source = history.replay_proofs(cases)
        self.assertEqual(source.count("theorem result (x : Bits) : "
                                      "(x.foldl tick start).2.1 ≤ (x.foldl tick start).2.2"), 4)
        altered = deepcopy(cases)
        altered[0]["reference"]["aux"][1] = 1
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            history.replay_proofs(altered)
        for value in (True, "sorry"):
            altered[0]["reference"]["aux"][1] = value
            with self.assertRaisesRegex(ValueError, "integer coefficients"):
                history.replay_proofs(altered)
