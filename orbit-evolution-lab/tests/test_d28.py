"""Regression and adversarial checks for the D2.8 clock comparison."""
from copy import deepcopy
from itertools import product
import unittest
from unittest.mock import patch

import d2
from oel import d28, d28clock as clock, d28lean, d28verify as verify, scanner
from oel.__main__ import read


class Clocks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = d2.EXAMPLES / "d28-clocks.json"
        cls.report = read(cls.path)
        cls.cases = {c["code"]: c for c in cls.report["cases"]}
        cls.trials = {(c["code"], t["scope"], t["g"]): t
                      for c in cls.cases.values() for t in c["trials"]}

    def test_round_trip_and_census(self):
        self.assertEqual(tuple(self.cases), (315, 1494, 14031, 1611, 11286, 20358,
                                             23643, 28724, 18015, 28707))
        self.assertEqual(self.report["shapes"], [1, 12, 216, 5248])
        self.assertEqual(len(self.trials), 100)
        self.assertEqual(d28.encode(self.report), self.path.read_text())
        self.assertEqual(d28lean.render(self.report)[0], (d2.EXAMPLES/"D28Clocks.lean").read_text())
        with patch.object(clock, "product", side_effect=AssertionError), \
                patch.object(clock, "shapes", side_effect=AssertionError), \
                patch.object(clock, "labels", side_effect=AssertionError):
            result = verify.check_evidence(self.report)
        self.assertEqual(result["counts"], dict(readers=6, cycles=89, bounded=5))
        self.assertEqual([list(c["cycle_gcd"].values()) for c in result["cases"]],
                         [[2,2], [3,3], [3,1], [2,2], [1,1], [1,2], [1,1], [1,1], [3,3], [1,2]])

    def test_solution_costs_and_functions(self):
        for scope in clock.SCOPES:
            for c, g, counts in [(315, 2, [0,0,0,5]), (1494, 3, [0,0,1,5]),
                                 (18015, 3, [0,0,0,2])]:
                t = self.trials[c, scope, g]
                self.assertEqual(t["counts"], counts)
                if c != 18015:
                    self.assertEqual(t["match"], dict(rotation=0, zero=0))
                else:
                    self.assertNotIn("match", t)
                r = t["reader"]
                def price(x):
                    return r["labels"][clock.read(r["next"], x)]
                self.assertEqual(price(0), 0)
                for x in [*range(1, 258), 1 << 512, (3 << 513), 2**1024-1]:
                    expected = ((x & -x).bit_length()-1 if c == 315 else x.bit_length() + (c == 18015))
                    self.assertEqual(price(x), expected % g)
                    y = scanner.tick(self.cases[c]["rows"], x)
                    self.assertEqual(price(y), (price(x)+1) % g)

    def test_rotation_and_canonical_ends(self):
        ref = self.trials[315,"positive",2]["reader"]
        changed = deepcopy(ref)
        changed["labels"] = [1, 1, 1, 0]
        self.assertEqual(d28.compare(changed, ref, 2), dict(rotation=1, zero=1))
        # Empty and all-zero prefixes are not positive canonical words.
        changed["labels"][0:2] = [0, 0]
        self.assertEqual(d28.compare(changed, ref, 2), dict(rotation=1, zero=0))
        changed["labels"][3] = 1
        self.assertEqual(d28.compare(changed, ref, 2), dict(witness=2))

    def test_modular_constraints_including_composite_and_disconnected(self):
        for g in range(2, 7):
            for mask in range(512):
                edges = [divmod(i, 3) for i in range(9) if mask & (1 << i)]
                lab = clock.labels(3, edges, g)
                any_solution = any(all((v[b]-v[a]) % g == 1 for a,b in edges)
                                   for v in product(range(g), repeat=3))
                self.assertEqual(lab is not None, any_solution)
                if lab:
                    self.assertTrue(all((lab[b]-lab[a]) % g == 1 for a,b in edges))

    def test_product_edges_are_actual_words(self):
        for c in d28.PANEL:
            rows = scanner.table(d28.decode(c))
            for dest in [(0,0), (1,1,2,2,0,0), (1,2,0,3,2,2,3,3), (0,1,2,3,0,2,1,0)]:
                _, pairs = clock.product(rows, dest)
                for scope, examples in pairs.items():
                    for edge, x in examples.items():
                        y = scanner.tick(rows, x)
                        self.assertTrue(clock.eligible(scope, x, y))
                        self.assertEqual(edge, (clock.read(dest, x), clock.read(dest, y)))
                    for x in range(128):
                        y = scanner.tick(rows, x)
                        if clock.eligible(scope, x, y):
                            self.assertIn((clock.read(dest, x), clock.read(dest, y)), examples)

    def test_scope_and_cycle_wraparound(self):
        self.assertTrue(clock.eligible("positive", 3, 0))
        self.assertTrue(clock.eligible("moving", 3, 0))
        self.assertTrue(clock.eligible("moving", 0, 1))
        self.assertFalse(clock.eligible("positive", 0, 1))
        rows = d28.decode(14031)
        verify.check_cycle(rows, "moving", 3, [0,1])
        with self.assertRaises(ValueError):
            verify.check_cycle(rows, "positive", 3, [0,1])
        with self.assertRaises(ValueError):
            verify.check_cycle(rows, "moving", 2, [0,1])
        with self.assertRaises(ValueError):
            verify.check_cycle(d28.decode(28724), "moving", 2, [3])
        with self.assertRaises(ValueError):
            verify.check_cycle(rows, "positive", 2, [23,57,115])

    def test_smaller_reader_and_bounded_miss(self):
        expected = [(14031,"positive",3), (1611,"positive",2), (1611,"moving",2),
                    (20358,"moving",2), (28707,"moving",2)]
        self.assertEqual([key for key, t in self.trials.items() if t["seeds"]], expected)
        self.assertEqual(max(len(t["seeds"]) for t in self.trials.values()), 11)
        # True clock fits its own examples once its actual size is allowed.
        with self.assertRaisesRegex(ValueError, "permits"):
            verify.reject_smaller(d28.decode(1494), "positive", 3, 3, [1, 2])
        with self.assertRaisesRegex(ValueError, "ineligible"):
            verify.reject_smaller(d28.decode(1611), "positive", 2, 4, [0])
        with self.assertRaisesRegex(ValueError, "permits"):
            verify.reject_smaller(d28.decode(1611), "moving", 2, 4, [2,3])

    def test_reconsider_edges_after_components_join(self):
        # (0,2) holds just after (1,2), but (1,0) rotates the component.
        # All three together are an odd cycle with no two-coloring.
        edges = {(1,2): 1, (0,2): 2, (1,0): 3}
        with patch.object(clock, "shapes", side_effect=lambda n: [()] if n == 3 else []), \
                patch.object(clock, "product", return_value=([], {"positive": edges})):
            self.assertEqual(clock.obstruction(d28.decode(315), "positive", 2, 3), [1,2,3])
        with self.assertRaisesRegex(RuntimeError, "valid clock"):
            clock.obstruction(d28.decode(1494), "positive", 3, 3)

    def test_reject_altered_reader_and_untrusted_data(self):
        r = deepcopy(self.trials[1494,"moving",3]["reader"])
        r["labels"][0] = 1
        with self.assertRaisesRegex(ValueError, "incorrect reader"):
            verify.check_reader(d28.decode(1494), "moving", 3, r)
        for field, value in [("nodes", True), ("counts", [False,0,0,5]), ("scope", "unrestricted")]:
            bad = deepcopy(self.report)
            bad["cases"][0]["trials"][0][field] = value
            with patch.object(d28, "build", return_value=self.report), \
                    patch.object(d28lean, "replay", side_effect=AssertionError):
                with self.assertRaisesRegex(ValueError, "do not reproduce"):
                    d28.verify(bad, replay=True)
