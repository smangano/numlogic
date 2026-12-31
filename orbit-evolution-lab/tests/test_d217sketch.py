"""D2.17 partial readers. The controls give seven transitions of a known proof."""

import json
import shutil
import unittest
from unittest.mock import patch

from oel import d213fit, d216plans, d217sketch, priced, scanner
from oel.d216controls import rows


# M14 on 315 with three destinations withheld. This tests completion only.
PARTIAL = dict(kind="sketch", reader=[1, 2, 3, None, 4, 4, None, None, 3, 2],
               gap=2, limit=6)


class Sketch(unittest.TestCase):
    def test_reject_invalid_sketch_before_search(self):
        bad = [None, [], {}, dict(PARTIAL, kind="price"), dict(PARTIAL, goal="cycles"),
               dict(PARTIAL, pay=[1]*10), dict(PARTIAL, ordered=1), dict(PARTIAL, code=315)]
        bad += [{k: v for k, v in PARTIAL.items() if k != drop} for drop in PARTIAL]
        bad += [dict(PARTIAL, limit=n) for n in (0, True, -1, 33, 1.5, "2", None)]
        bad += [dict(PARTIAL, gap=g) for g in (0, False, 3, 2.0, "1", None)]
        bad += [dict(PARTIAL, reader=r) for r in (
            [0, 0], [None, -1], [None, 1], [None, False], [None, 0.0], [None, "0"],
            [None, []], (None, 0), [None]*3, [None]*18, None, "bit", [])]
        with patch.object(d216plans, "search", side_effect=AssertionError):
            for plan in bad:
                with self.subTest(plan=plan), self.assertRaises(ValueError):
                    d217sketch.search(rows(315), plan)

    def test_no_solver_when_all_fills_have_witnesses(self):
        with patch.object(d213fit, "fit", side_effect=AssertionError):
            plan = dict(PARTIAL, reader=[None, None], gap=1, limit=32)
            got = d217sketch.search(rows(315), plan)
        self.assertEqual(got, dict(status="miss", args=None, trace=[
            dict(holes=[0, 1], tested=1, total=1, limit=32, outcome="exhausted",
                 trials=[dict(fill=[0, 0], outcome="witness", witness=dict(x=1, y=2))])]))

    def test_large_space_enumerates_only_requested_prefix(self):
        with patch.object(d213fit, "fit", return_value=None) as fit:
            plan = dict(PARTIAL, reader=[None]*16, limit=32)
            got = d217sketch.search(rows(7998), plan)
        summary, = got["trace"]
        self.assertEqual((got["status"], summary["outcome"], summary["total"]),
                         ("miss", "limit", 8**16))
        self.assertEqual(summary["tested"], 32)
        self.assertEqual([call.args[1] for call in fit.call_args_list],
                         [(0,)*14 + divmod(i, 8) for i in range(32)])

    def test_bad_table_or_fitter_error_cannot_count_as_a_miss(self):
        with patch.object(d213fit, "fit", side_effect=RuntimeError("offline")):
            with self.assertRaises(ValueError):
                d217sketch.search([[0, 1]]*6, PARTIAL)
            with self.assertRaisesRegex(RuntimeError, "offline"):
                d217sketch.search(rows(7998), PARTIAL)

    def test_candidate_must_match_fixed_and_filled_cells_and_stride(self):
        plan = dict(PARTIAL, reader=[None, 1, 0, 1], gap=1)
        unit = dict(next=[0, 1, 0, 1], pay=[1]*4, end=[0, 0], gap=1)
        for wrong in (dict(unit, next=[0, 0, 0, 1]), dict(unit, next=[1, 1, 0, 1]),
                      dict(unit, gap=2), dict(unit, pay=[9]*4)):
            with patch.object(d213fit, "fit", return_value=wrong):
                with self.assertRaisesRegex(RuntimeError, "outside requested"):
                    d217sketch.search(rows(7998), plan)

    def test_stops_at_first_fit_and_checks_trace_identity(self):
        plan = dict(PARTIAL, reader=[None, 1, 0, 1], gap=1)
        unit = dict(next=[0, 1, 0, 1], pay=[1]*4, end=[0, 0], gap=1)
        with patch.object(d213fit, "fit", return_value=unit) as fit:
            result = d217sketch.search(rows(7998), plan)
        self.assertEqual(fit.call_count, 1)
        self.assertEqual(result["trace"][0]["tested"], 1)
        self.assertEqual(result["trace"][0]["outcome"], "candidate")
        other = dict(kind="price", status="candidate", args=unit,
                     trace=[dict(reader=[1, 1, 0, 1], gap=1, witness=None, outcome="candidate")])
        with patch.object(d216plans, "search", return_value=other):
            with self.assertRaisesRegex(RuntimeError, "another completion"):
                d217sketch.search(rows(7998), plan)

    @unittest.skipUnless(shutil.which("z3"), "fresh integer fits require Z3")
    def test_sixth_fill_of_known_315_reader_works(self):
        plan = json.loads(json.dumps(PARTIAL))
        limited = d217sketch.search(rows(315), dict(plan, limit=5))
        with patch.object(d213fit, "fit", wraps=d213fit.fit) as fit:
            got = d217sketch.search(rows(315), plan)
        self.assertEqual(plan, PARTIAL)
        self.assertEqual(limited["status"], "miss")
        self.assertIsNone(limited["args"])
        self.assertEqual(limited["trace"][0]["outcome"], "limit")
        self.assertEqual(got["status"], "candidate")
        trace, = got["trace"]
        self.assertEqual(trace["holes"], [3, 6, 7])
        self.assertEqual((trace["total"], trace["tested"], trace["outcome"]), (125, 6, "candidate"))
        self.assertEqual(trace["trials"][:5], limited["trace"][0]["trials"])
        self.assertEqual(trace["trials"][3], dict(fill=[0, 0, 3], outcome="witness",
                                                 witness=dict(x=16, y=36)))
        self.assertEqual(trace["trials"][-1]["fill"], [0, 1, 0])
        self.assertEqual(fit.call_count, 5)
        self.assertEqual(got["args"]["next"], [1, 2, 3, 0, 4, 4, 1, 0, 3, 2])
        table = scanner.table(rows(315))
        priced.check(table, got["args"], priced.produce(table, got["args"]))
