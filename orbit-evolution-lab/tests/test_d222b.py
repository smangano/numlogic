"""Check D2.22b splitting and screening without running a timed search."""

from itertools import product
import shutil
from time import monotonic
import unittest

from oel import d222bsplit as splits, d222tasks, priced, scanner


TABLE = scanner.table(d222tasks.rows(315))
START = tuple(q for q, _ in TABLE)
# Archived two-tick reader from examples/d2/D27Ordered.lean.
KNOWN = (1, 2, 3, 0, 4, 4, 1, 0, 3, 2)


def reach(shape, bits):
    state = 0
    for bit in bits:
        state = shape[2*state+bit]
    return state


class Splitting(unittest.TestCase):
    def test_remaining_public_tasks(self):
        rows = splits.tasks()
        self.assertEqual([r["code"] for r in rows], [
            315, 5022, 13814, 13815, 13820, 14247, 17169, 28706, 28935, 40338, 40374, 40554])
        self.assertEqual(len({r["family"] for r in rows}), 6)

    def test_canonical_drops_unreachable_states(self):
        shape, order = splits.canonical((3, 2, 1, 1, 0, 2, 3, 2))
        self.assertEqual(order, (0, 3, 2))
        self.assertEqual(shape, (1, 2, 1, 2, 0, 2))

    def test_self_loops_and_reset(self):
        # Splitting the only state should allow every reachable two-state reader.
        children = list(splits.children((0, 0)))
        expected = {s for s in product(range(2), repeat=4) if 1 in s[:2]}
        self.assertEqual(len(children), len(expected))
        self.assertEqual({s for s, p in children if tuple(p) == (0, 0)}, expected)

    def test_projections_and_two_splits_to_known_reader(self):
        found = False
        for first, p in splits.children(START):
            for second, q in splits.children(first):
                self.assertEqual(len(second), 10)
                self.assertEqual(splits.canonical(second)[0], second)
                self.assertEqual((p[0], q[0]), (0, 0))
                self.assertEqual(set(q), set(range(4)))
                for i, target in enumerate(second):
                    self.assertEqual(q[target], first[2*q[i//2]+i%2])
                    self.assertEqual(p[q[target]], START[2*p[q[i//2]]+i%2])
                found |= second == KNOWN
        self.assertTrue(found)

    def test_suffix_keeps_exactly_the_joint_information(self):
        for k in (1, 2, 3):
            shape = splits.suffix(START, k)
            by_state, by_pair = {}, {}
            for length in range(8):
                for word in product(range(2), repeat=length):
                    state = reach(shape, word)
                    pair = reach(START, word), ((0,)*k+word)[-k:]
                    self.assertEqual(by_state.setdefault(state, pair), pair)
                    self.assertEqual(by_pair.setdefault(pair, state), state)

    def test_empty_word_terminal_fee(self):
        # 2 is read as 0 then 1, ending back at zero. 1 ends at state 2.
        self.assertEqual(splits.delta(START, 0, 2), (2, 1, 0, 0, 1, 0, 0, 0, 0, 0))
        self.assertEqual(splits.delta(START, 1, 0), (-1, 0, -1, 0, 0, 0, 0, 1, 0, -1))

    def test_joint_obstruction_breaks(self):
        # At stride 2 neither pair suffices on its own. Together they gain
        # two digits and lose no event. The five-state price separates them.
        pairs = [(4, 9), (5, 12)]
        for x, y in pairs:
            self.assertEqual(scanner.orbit(TABLE, x, 2)[-1], y)
            self.assertFalse(splits.witness(START, [(x, y)]))
        weights = dict(splits.witness(START, pairs))
        self.assertEqual(weights.keys(), {4, 5})
        self.assertGreater(weights[4], 0)
        self.assertEqual(weights[4], weights[5])
        changes = zip(*(splits.delta(START, x, y) for x, y in pairs))
        self.assertEqual(tuple(map(sum, changes)), (2, 1, 0, 0, 1, 0, 0, 0, 0, 0))
        self.assertFalse(splits.witness(KNOWN, pairs))
        # Equal-width reversals never certify a strict width gain.
        self.assertFalse(splits.witness(START, [(2, 3), (3, 2)]))


class RationalModel(unittest.TestCase):
    def test_scale_then_remove_common_factor(self):
        model = "sat\n((c0 (/ 4.0 3.0))\n (c1 (/ 6 5)) (c2 4.0) (c3 0))"
        self.assertEqual(splits._integers(["c0", "c1", "c2", "c3"], model), [10, 9, 30, 0])

    def test_require_complete_exact_model(self):
        for model in ("sat ((c0 1))", "sat ((c0 1) (c1 2)) junk",
                      "sat ((c1 2) (c0 1))", "sat ((c0 1.33?) (c1 2))"):
            with self.subTest(model=model), self.assertRaises(RuntimeError):
                splits._integers(["c0", "c1"], model)


@unittest.skipUnless(shutil.which("z3"), "requires Z3")
class PriceFit(unittest.TestCase):
    def test_expired_budget(self):
        with self.assertRaises(TimeoutError):
            splits.fit(TABLE, KNOWN, 2, monotonic()-1)

    def test_only_full_certificates_count(self):
        self.assertIsNone(splits.fit(TABLE, START, 2, monotonic()+10))
        args = splits.fit(TABLE, KNOWN, 2, monotonic()+10)
        self.assertEqual(tuple(args["next"]), KNOWN)
        self.assertEqual(args["gap"], 2)
        priced.check(TABLE, args, priced.produce(TABLE, args))


class Archive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from oel import d222b
        cls.report = d222b.check()

    def test_winners_and_matched_comparison(self):
        from oel import d222b
        cases = self.report["cases"]
        self.assertTrue(all(not c["extensions"] for c in cases))
        self.assertEqual([[c["code"] for c in cases if c["runs"][i]["price"]] for i in range(4)],
                         [[315, 28706], [315, 28706], [28706], []])
        self.assertEqual(d222b.matched(self.report), (17, [
            dict(attempts=1674, infeasible=643, unresolved=7),
            dict(attempts=1674, infeasible=105, unresolved=0)]))
        for c in cases:
            table = scanner.table(c["rows"])
            e = c["example"]
            pairs = {x: scanner.orbit(table, x, e["gap"])[-1] for x in range(64)}
            self.assertLess(min(splits.weighted(e["after"], pairs, e["weights"])), 0)
            self.assertTrue(splits.witness(e["after"], list(pairs.items())))

    def test_notebook_and_lean_inputs(self):
        from oel import d222b, d222lean
        package = (d222tasks.ROOT / "orbit-evolution-lab/wolfram/D222bSplits.wl").read_text()
        self.assertIn(f'reportSHA="{d222b.PIN}"', package)
        certs = list(d222b.certificates(self.report))
        self.assertEqual(len(certs), 5)
        self.assertEqual(d222lean._source(certs), (d222b.HERE / "D222b.lean").read_text())

    def test_full_check_rejects_tampered_charges(self):
        from copy import deepcopy
        from oel import d222b
        r = deepcopy(self.report["cases"][0]["runs"][0])
        r["price"].update(pay=[1]*10, end=[0]*5)
        with self.assertRaises(ValueError):
            d222b._check_run(TABLE, r, 20)

    def test_split_is_real_but_replacement_obstruction_survives(self):
        from oel import d222b
        c = next(c for c in self.report["cases"] if c["code"] == 40338)
        e = c["example"]
        table = scanner.table(c["rows"])
        pairs = {x: scanner.orbit(table, x, e["gap"])[-1] for x in range(64)}
        self.assertEqual(e["weights"], [[7, 1], [10, 1]])
        self.assertEqual(min(splits.weighted(e["after"], pairs, e["weights"])), -1)
        weights = splits.witness(e["after"], list(pairs.items()))
        self.assertEqual(weights, [[1, 1], [7, 1], [10, 1], [13, 1]])
        self.assertEqual(splits.weighted(e["after"], pairs, weights),
                         [4, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0])
        with self.assertRaisesRegex(ValueError, "projection"):
            d222b.example_check(table, dict(e, projection=[0, 1, 2, 0]))
        with self.assertRaisesRegex(ValueError, "witness"):
            d222b.example_check(table, dict(e, weights=[[7, 1]]))

    def test_guide_only_triggers_longer_controls(self):
        from oel import d222brun
        runs = self.report["cases"][0]["runs"]
        self.assertFalse(d222brun.exclusive(runs))
        self.assertTrue(d222brun.exclusive([runs[0], *runs[2:]]))
        self.assertFalse(d222brun.exclusive(runs[1:]))
