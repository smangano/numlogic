"""Data-only D2.16 search. Candidate output by itself earns no proof credit."""

from itertools import islice
import shutil
import unittest
from unittest.mock import patch

from oel import d213, d213fit, d216plans, priced, scanner


HALF = [[0, 0], [0, 1]] * 3           # 7998
SUCCESSOR = [[1, 0], [0, 0], [2, 1], [1, 1], [2, 0], [1, 0]]
ROWS315 = [[1, 1], [2, 0], [1, 0], [0, 1], [0, 0], [0, 0]]
PRICE = dict(kind="price", reader="bit", gap=1)


class Plans(unittest.TestCase):
    def test_only_the_requested_plan_can_enter_search(self):
        malformed = [None, [], {}, dict(kind="increase", credits=[2, 1, 0]),
                     dict(kind="price", reader="bit"), dict(kind="other"),
                     dict(PRICE, code=315), dict(PRICE, path="x"), dict(PRICE, ordered=1),
                     dict(PRICE, pay=[1, 1]), dict(PRICE, end=[0]), dict(PRICE, goal="cycles")]
        malformed += [dict(kind="price", ordered=v) for v in (False, 0, 17, 1.0)]
        malformed += [dict(PRICE, gap=v) for v in (True, 0, 3, "2")]
        malformed += [dict(PRICE, reader=v) for v in (
            "scan(scan(scan(scan(bit))))", "parity(bit);", "reader(1,0)", {"next": [0, 0]},
            (0, 0), [0, False], [0, -1], [0, 1], [], [0] * 3, [0] * 18)]
        with patch.object(d213fit, "fit", side_effect=AssertionError):
            for plan in malformed:
                with self.subTest(plan=plan), self.assertRaises(ValueError):
                    d216plans.search(HALF, plan)
            for bad in ([[0, 1]]*6, [[True, 0]]*6):
                with self.assertRaises(ValueError):
                    d216plans.search(bad, PRICE)

    def test_unsupported_term_and_dominance_are_distinct(self):
        with patch.object(d213fit, "fit", side_effect=AssertionError):
            large = d216plans.search(ROWS315, dict(PRICE, reader="scan(lag(lag(bit)))"))
            miss = d216plans.search(ROWS315, PRICE)
        self.assertEqual(large["trace"], [
            dict(reader=None, gap=1, outcome="state_limit", witness=None)])
        self.assertEqual(miss, dict(status="miss", kind="price", args=None, trace=[
            dict(reader=[0, 0], gap=1, outcome="witness", witness=dict(x=1, y=2))]))
        self.assertEqual(scanner.tick(scanner.table(ROWS315), 1), 2)

    def test_solver_errors_are_not_misses(self):
        with patch.object(d213fit, "fit", side_effect=RuntimeError("offline")):
            with self.assertRaisesRegex(RuntimeError, "offline"):
                d216plans.search(HALF, PRICE)

    def test_valid_proof_for_another_plan_cannot_earn_credit(self):
        unit = {"next": [0, 0], "pay": [1, 1], "end": [0], "gap": 1}
        for wrong in (dict(unit, gap=2), dict(unit, pay=[9, 9]),
                      dict(unit, next=[1, 1, 1, 1], pay=[1]*4, end=[0, 0])):
            with patch.object(d213fit, "fit", return_value=wrong):
                with self.assertRaisesRegex(RuntimeError, "outside requested"):
                    d216plans.search(HALF, PRICE)

    def test_increase_has_its_own_credit_conditions(self):
        plan = dict(kind="increase")
        with patch.object(d213fit, "fit", side_effect=AssertionError):
            got = d216plans.search(SUCCESSOR, plan)
            self.assertEqual(got, dict(kind="increase", status="candidate",
                                       args=dict(credits=[2, 1, 0]),
                                       trace=[dict(outcome="candidate", tested=2)]))
            self.assertEqual(scanner.orbit(scanner.table(SUCCESSOR), 0, 10), list(range(11)))
            # Keep the same flush but break the q=0, bit=1 transition.
            broken = [SUCCESSOR[0], [1, 0], *SUCCESSOR[2:]]
            for rows, count in ((HALF, 0), (broken, 2)):
                miss = d216plans.search(rows, plan)
                self.assertEqual(miss, dict(kind="increase", status="miss", args=None,
                                            trace=[dict(outcome="no_credit", tested=count)]))


@unittest.skipUnless(shutil.which("z3"), "fresh integer fits require Z3")
class Fitting(unittest.TestCase):
    def test_size_order_is_the_same_search_and_stops_at_first(self):
        ordered = dict(kind="price", ordered=16)
        self.assertEqual(d216plans.search(HALF, ordered), d216plans.search(HALF, PRICE))
        miss = d216plans.search(ROWS315, ordered)
        self.assertEqual(miss["status"], "miss")
        self.assertIsNone(miss["args"])
        self.assertEqual([(r["reader"], r["gap"]) for r in miss["trace"]],
                         [(list(shape), gap) for shape, _ in islice(d213._ordered(), 16)
                          for gap in (1, 2)])
        self.assertEqual({r["outcome"] for r in miss["trace"]}, {"unsat", "witness"})

    def test_term_and_raw_transitions_use_the_same_fitter(self):
        named = d216plans.search(HALF, dict(PRICE, reader="parity(bit)"))
        table = d216plans.search(HALF, dict(PRICE, reader=[0, 1, 1, 0]))
        self.assertEqual(named, table)
        self.assertEqual(named["args"]["next"], [0, 1, 1, 0])
        self.assertEqual(named["status"], "candidate")

    def test_existing_315_reader_supplies_no_prices(self):
        shape = [1, 2, 3, 0, 4, 4, 1, 0, 3, 2]  # M14, unpriced transitions only
        plan = dict(PRICE, reader=shape, gap=2)
        result = d216plans.search(ROWS315, plan)
        self.assertEqual(result["status"], "candidate")
        args = result["args"]
        self.assertEqual(args["next"], shape)
        self.assertEqual(args["pay"], [1, 1, 2, 3, 1, 1, 2, 1, 1, 3])
        self.assertEqual(args["end"], [0, 0, 1, 0, 0])
        table = scanner.table(ROWS315)
        priced.check(table, args, priced.produce(table, args))
