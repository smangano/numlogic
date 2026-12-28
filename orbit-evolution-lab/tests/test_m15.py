"""Private fixtures. These never enter the producer's data stream."""
from itertools import islice
import unittest

import m15
from oel import m15check, m15program as lang, m15proof as proof
from oel.m15trial import Trial, System, edge_sets, cost
from oel.scanner import tick


class TestProcedures(unittest.TestCase):
    reader = ("first", 1, 2, 1, 0)
    reference = lang.Plan(reader, "flat", -1, (), ("first", True),
                          "flat", 1, 0, ("up", 1))

    def test_system_and_counter(self):
        for seed in range(8):
            s = System(seed)
            self.assertEqual(set(s.rules), set(m15check._BLOCKS.values()))
            rows = [v for pair in m15check._ROWS for v in pair]
            for i, u, v, delta in s.ticks[:384]:
                self.assertEqual(v, tick(rows, u ^ m15check._START[i]))
                self.assertEqual(cost(i+1, v)-cost(i, u), delta)
                self.assertLessEqual(delta, 0)

    def test_generic_and_specialized_shapes(self):
        for seed in (0, 3):
            a = lang.schedule("evolution", seed, set())
            b = lang.schedule("fresh_random", seed, set())
            self.assertEqual(next(a), next(b))
            for _ in range(63):
                self.assertEqual(a.send(0), b.send(0))
            self.assertNotEqual([a.send(1) for _ in range(12)],
                                [b.send(1) for _ in range(12)])
        self.assertEqual(len(set(islice(lang.directed(set()), 64))), 64)
        self.assertEqual(lang.measure(self.reader, 0, 0), 1)
        self.assertEqual(lang.measure(self.reader, 1, 0), 0)
        self.assertEqual(lang.measure(self.reader, 0, 15), 5)
        self.assertEqual(lang.measure(("first",0,1,0,1), 0, 0), None)

    def test_proxies_are_never_wins(self):
        t = Trial("evolution", 0)
        for op in ("runs", "count", "last"):
            p = (op, 0, 1, 0, 1)
            self.assertTrue(m15check.fold_gain(p, "W")["ok"])
            self.assertTrue(t.prefix(p)[1])
        self.assertIsNone(t.evidence)
        self.assertFalse(proof.accepts([0]*240))
        self.assertIsNone(lang.potential([(1, 0, 1), (0, 1, 0)]))
        self.assertEqual(lang.potential([(1, 0, 1), (0, 1, -1)]), {0:0, 1:1})
        self.assertFalse(proof.accepts([True]*240))

    def test_signed_edge_split(self):
        rows = [(0, 8, 2, 1, 3, 1), (0, 8, 2, 1, 1, 0)]
        self.assertEqual(len(edge_sets(rows, ("up",1), 2)), 3)
        self.assertEqual(len(edge_sets(rows, ("none",0), 2)), 4)
        self.assertEqual(len(proof.EDGES), 120)
        self.assertTrue(any(x[2] == 0 and y[2] == 9 and d == -1 for x,y,d in proof.EDGES))

    def test_private_fixture_and_missing_premise(self):
        t = Trial("evolution", 0)
        a = lang.Plan(("use", "motion"), *self.reference.parts()[1:])
        self.assertEqual(t.attempt(a)[1], "absent helper")
        # Test the table, not an external Lean installation, in Python CI.
        from unittest.mock import patch
        with patch.object(proof, "kernel", return_value="fixture only") as fake:
            self.assertEqual(t.attempt(self.reference)[1], "closed")
            fake.assert_called_once()
        self.assertEqual(len(t.evidence["edges"]), 120)
        prices = t.evidence["prices"]
        self.assertTrue(proof.accepts(prices))
        self.assertFalse(proof.accepts(prices[1:]))
        self.assertIn("M15.verify", proof.source(prices))
        self.assertNotIn("SmallMachine13814Bound", proof.source(prices))
        bad = list(prices)
        for x, y, delta in proof.EDGES:
            if delta > 0:
                bad[proof.KEYS.index(x)] = 0
                break
        with self.assertRaises(ValueError):
            proof.source(bad)
        b = Trial("evolution",0,mask=self.reader)
        self.assertEqual(b.attempt(self.reference)[1], "withheld")
        self.assertEqual(b.attempt(a)[1], "absent helper")
        self.assertIsNone(b.evidence)
