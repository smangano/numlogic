"""Hand-checkable metric and access controls for the blind M06 policies."""

from dataclasses import FrozenInstanceError
from pathlib import Path
import unittest

from orbitlab import Rule
from orbitlab.observers import Budget, Transcript, score, summarize


CASE = "1a2b3c4d5e6f7081"
STARTS = (4, 5, 6, 7)
SMALL = Budget("small", STARTS, 8, 16, 3)
HALVES = ((4, 2, 1, 0), (5, 2, 1, 0), (6, 3, 1, 0), (7, 3, 1, 0))
ODD_TO_12 = ((4, 2, 1, 12), (5, 12, 6, 3), (6, 3, 12, 6), (7, 12, 6, 3))


def histories(rule, budget):
    return tuple(tuple(rule.trace(seed, budget.ticks)) for seed in budget.starts)


class MetricTests(unittest.TestCase):
    def test_four_starts_by_hand(self):
        self.assertEqual(histories(Rule("halve", ["shr", "x", 1]), SMALL), HALVES)
        self.assertEqual(histories(Rule("odd to 12", ["parity", 12, ["shr", "x", 1]]), SMALL),
                         ODD_TO_12)
        # Only B's seed 6 repeats. Only 5 and 7 meet synchronously on B.
        # One-bit edges are 4-5, 4-6, 5-7 and 6-7. On B, only 5-7 agree at t=1.
        a = dict(descents=4, descent_sum=4, max_descent=1, peak_bits=3,
                 repeats=0, merges=6, flip_pairs=4, flip_changes=2)
        b = dict(descents=4, descent_sum=7, max_descent=3, peak_bits=4,
                 repeats=1, merges=1, flip_pairs=4, flip_changes=3)
        self.assertEqual(summarize(SMALL, HALVES), a)
        self.assertEqual(summarize(SMALL, ODD_TO_12), b)
        result = score(Transcript(CASE, SMALL, (HALVES, ODD_TO_12)))
        self.assertEqual(result, {"score": 2, "flagged": None, "summaries": [a, b]})

    def test_probe_split_and_unfinished_descent(self):
        probes = Budget("probes", STARTS, 4, 8, 2)
        pair = tuple(tuple(states[:3] for states in side) for side in (HALVES, ODD_TO_12))
        result = score(Transcript(CASE, probes, pair))
        self.assertIs(result["flagged"], True)
        self.assertEqual(result["score"], 6)
        # The miss at seed 5 contributes the sentinel to the max, never the sum.
        self.assertEqual(result["summaries"][1]["descents"], 3)
        self.assertEqual(result["summaries"][1]["max_descent"], 3)
        self.assertEqual(result["summaries"][1]["descent_sum"], 4)
        fixed = tuple((seed,) * 3 for seed in STARTS)
        no_split = score(Transcript(CASE, probes, (fixed, pair[1])))
        self.assertIs(no_split["flagged"], False)
        self.assertEqual(no_split["score"], 3)
        self.assertEqual(no_split["summaries"][0], dict(
            descents=0, descent_sum=0, max_descent=3, peak_bits=3,
            repeats=4, merges=0, flip_pairs=4, flip_changes=4))

    def test_three_shifts_require_a_larger_start(self):
        root = Path(__file__).resolve().parents[1] / "examples"
        rules = [Rule.from_json((root / f"shift-{n}.json").read_text(encoding="utf-8"))
                 for n in (1, 2, 3)]
        small = Budget("small", tuple(range(2, 8)), 8, 16, 32)
        below = [histories(rule, small) for rule in rules]
        self.assertEqual(len(set(below)), 1)
        self.assertEqual(score(Transcript(CASE, small, below[:2]))["score"], 0)
        with self.assertRaises(ValueError):
            small.authorize((*small.starts, 8), small.ticks)
        probe = Budget("probes", (8,), 8, 16, 1)
        above = [histories(rule, probe) for rule in rules]
        self.assertEqual([side[0][1] for side in above], [6, 4, 12])
        self.assertTrue(score(Transcript(CASE, probe, above[1:]))["flagged"])

    def test_budget_only_limits_starts_and_ticks(self):
        grant = Budget("small", (2,), 8, 16, 3)
        # Growth after a descent still counts toward the peak.
        states = ((2, 1, 1 << 8192, 0),)
        summary = summarize(grant, states)
        self.assertEqual(summary["peak_bits"], 8193)
        self.assertEqual((summary["flip_pairs"], summary["flip_changes"]), (0, 0))
        self.assertEqual(summary["max_descent"], 1)


class AccessTests(unittest.TestCase):
    def test_only_histories_affect_the_ranking(self):
        original = score(Transcript(CASE, SMALL, (HALVES, ODD_TO_12)))
        other = score(Transcript("f" * 16, SMALL, (HALVES, ODD_TO_12)))
        self.assertEqual(original, other)
        swapped = score(Transcript(CASE, SMALL, (ODD_TO_12, HALVES)))
        self.assertEqual(swapped["summaries"], original["summaries"][::-1])
        self.assertEqual(swapped["score"], original["score"])
        self.assertEqual(swapped["flagged"], original["flagged"])

    def test_grants_and_histories_are_snapshots(self):
        starts = list(STARTS)
        budget = Budget("small", starts, 8, 16, 3)
        rows = [[list(trace) for trace in side] for side in (HALVES, ODD_TO_12)]
        data = Transcript(CASE, budget, rows)
        starts.clear()
        rows[0][0].append(999)
        rows[1].clear()
        self.assertEqual(data.histories, (HALVES, ODD_TO_12))
        self.assertEqual(data.budget, SMALL)
        with self.assertRaises(FrozenInstanceError):
            budget.ticks = 4
        with self.assertRaises(FrozenInstanceError):
            data.histories = ()
        self.assertFalse(hasattr(data, "__dict__"))
        self.assertFalse(hasattr(budget, "__dict__"))

    def test_bad_grants_and_requests(self):
        for args in [("source", STARTS, 8, 16, 3), ("small", (), 8, 16, 3),
                     ("small", (4, 4), 8, 16, 3), ("small", (1,), 8, 16, 3),
                     ("small", (8,), 8, 16, 3), ("small", (4.0,), 8, 16, 3),
                     ("probes", (7,), 8, 16, 3), ("probes", (16,), 8, 16, 3),
                     ("small", STARTS, 8, 8, 3), ("small", STARTS, 8, 16, 0),
                     ("small", STARTS, 8, 16, True)]:
            with self.subTest(args=args), self.assertRaises(ValueError):
                Budget(*args)
        SMALL.authorize(STARTS, 3)
        for starts, ticks in [(STARTS[:-1], 3), ((*STARTS, 8), 3), (STARTS[::-1], 3),
                              ((4.0, 5, 6, 7), 3), ((2, 5, 6, 7), 3),
                              (STARTS, 4), (STARTS, 2), (STARTS, 3.0)]:
            with self.subTest(starts=starts, ticks=ticks), self.assertRaises(ValueError):
                SMALL.authorize(starts, ticks)

    def test_reject_side_channels_and_truncated_histories(self):
        class TaggedState(int):
            label = "hit"

        def call():
            self.fail("must never invoke supplied code")

        for name in ["Pair 3729 A", 3729, "a" * 15, "a" * 16 + "\n", call]:
            with self.subTest(name=name), self.assertRaises(ValueError):
                Transcript(name, SMALL, (HALVES, HALVES))
        for side in [HALVES[:3], HALVES * 2, HALVES[::-1], call,
                     [(4, 2), *HALVES[1:]], [(4, 2, 1, 0, 0), *HALVES[1:]],
                     *[[(4, 2, bad, 0), *HALVES[1:]]
                       for bad in (-1, True, 1.0, "1", call, TaggedState(1))]]:
            with self.subTest(side=side), self.assertRaises(ValueError):
                Transcript(CASE, SMALL, (HALVES, side))
        with self.assertRaises(ValueError):
            Transcript(CASE, SMALL, (HALVES, HALVES, HALVES))
        with self.assertRaises(ValueError):
            score({"case_id": CASE, "label": True})


if __name__ == "__main__":
    unittest.main()
