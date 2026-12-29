"""Post-run reader controls using only synthetic entries and in-memory events."""
from collections import Counter, defaultdict
import unittest

import references as r


PAIR = dict(pattern="P width = wA1y wA2x", least_cost=16, checker=True)
PASS = dict(failures=0, complete=True)
NEAR = dict(failures=1, complete=True, replayed=True, tried=10, witness=[1, 1])


class ReferenceTests(unittest.TestCase):
    def test_structural(self):
        # Exchange 0 and 1. From the two starts the first zero reaches
        # the same state but emits different bits, which are discarded.
        a = [[2, 0], [0, 0], [2, 1], [2, 1], [2, 0], [1, 0]]
        b = [[2, 1], [2, 1], [2, 0], [1, 0], [2, 0], [0, 0]]
        c = [[1, 0], [1, 1], [2, 1], [0, 0], [2, 0], [0, 1]]
        eligible = r.structural([a, b, c])
        self.assertEqual(eligible["Renaming"], [(0, 1)])
        self.assertEqual(eligible["Even branch"], [(0, 1)])
        self.assertEqual(eligible["Odd branch"], [])
        self.assertEqual(eligible["One tick"], [(0,), (1,), (2,)])
        self.assertEqual(eligible["Pair"], [(1,), (2,)])
        self.assertEqual(eligible["One flush"], [(0,), (1,)])

    def test_prices_coverage_and_reversal(self):
        self.assertEqual(len(list(r.variants(PAIR, 3))), 6)
        entry = dict(pattern="S even < +wA1x wA1x", least_cost=15, checker=False)
        self.assertEqual(len(list(r.variants(entry, 3))), 3)
        for change in (dict(least_cost=14), dict(checker=True)):
            with self.assertRaises(ValueError):
                list(r.variants(entry | change, 3))

    def test_alias_integrity(self):
        a, b = r.variants(PAIR, 1)
        first = [(1, 16, b), (1, "fit", PASS)]
        for rest in ([], [(2, 16, b), (2, "alias", 1)], [(2, 16, a), (2, "alias", 2)],
                     [(2, 16, a), (2, "fit", PASS)], [(2, 17, a), (2, "alias", 1)]):
            with self.subTest(rest=rest), self.assertRaises(ValueError):
                list(r.proposals(first + rest))

    def test_raw_before_screens(self):
        # A reversed spelling wins, its alias gets no second screen.
        ref = dict(PAIR, name="example", eligible_bindings=[[1]], instances=[])
        targets = {claim: ref for claim in r.variants(ref, 2)}
        a, ar, b, br = targets
        fit = [(1, 16, ar), (1, "fit", PASS), (2, 16, b), (2, "fit", PASS),
               (3, 16, a), (3, "alias", 1), (4, 16, br), (4, "alias", 2)]
        totals, available, traces = defaultdict(Counter), {}, {}
        items = list(r.reconcile(fit, {1: NEAR, 2: None}, {2: "available"}, targets,
                                 set(), totals, available, traces))
        self.assertEqual(items, [(1, ar, "near"), (2, b, "available")])
        self.assertEqual(traces[1]["phase"], "challenge")
        self.assertEqual(traces[2]["alias"], 4)
        self.assertEqual(available, {2: (16, "P")})
        self.assertEqual(totals[16, "P"]["raw"], 4)
        traces[1].update(original="near", final="near")
        traces[2].update(original="not_dispatched", final="universal")
        excluded = dict(name="excluded", eligible_bindings=[], instances=[], checker=True)
        absent = dict(name="absent", eligible_bindings=[[0, 1]], instances=[], checker=False)
        cells = r.matrix([ref, excluded, absent])
        self.assertEqual(cells["appeared"]["covered"], 1)
        self.assertEqual(cells["absent"]["unsupported"], 1)
        self.assertEqual(cells["no_eligible_instance"], ["excluded"])
        self.assertEqual((ref["raw"], ref["distinct"]), (4, 2))
        self.assertEqual((ref["eligible_raw"], ref["eligible_distinct"]), (2, 1))
        self.assertEqual(ref["eligible_final"], {"universal": 1})

    def test_multiple_contrast_probes(self):
        events = [(2, "universal", {}), (2, "contrast", [], PASS), (2, "contrast", [], NEAR)]
        scopes = {2: "available"}
        outcomes = r.read_checks(events, scopes, continuation=True)
        totals = defaultdict(Counter)
        r.apply_outcomes(totals, {2: (16, "P")}, outcomes)
        self.assertEqual(totals[16, "P"], Counter(attempted=1, universal=1, contrasted=1))
        for bad in (events[:-1], events * 2, events + [(2, "no_contrast")],
                    [(2, "scope", "available")]):
            with self.assertRaises(ValueError):
                r.read_checks(bad, scopes, continuation=True)


if __name__ == "__main__":
    unittest.main()
