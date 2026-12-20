"""Source-visible control, blind ranking and post-evaluation denominators."""

from itertools import permutations
import unittest
from unittest.mock import patch

from orbitlab import Rule, describe_pair
from orbitlab.ranking import METHODS, aggregate, probe_overlap, rank_scores, source_score


def syntax(left, right):
    parent, child = Rule("A", left), Rule("B", right)
    return source_score(parent, child, describe_pair(parent, child)["edit"], 256)


def scored_rows(small, hits):
    scores = {f"{i:016x}": dict(small=value, probes=0, source=0)
              for i, value in enumerate(small)}
    ranks = rank_scores(scores)
    return [dict(id=case, hit=i in hits, probe_flag=False, scores=scores[case],
                 ranks=ranks[case], family_id="A", edit_kind="operator")
            for i, case in enumerate(scores)]


class SourceTests(unittest.TestCase):
    def test_exact_threshold_and_branches_without_any_orbit_ticks(self):
        with patch.object(Rule, "step", side_effect=AssertionError("orbit access")):
            # 2 << 6 = 128 versus 2 << 7 = 256, including the even branch.
            self.assertEqual(syntax(["parity", "x", ["shl", 2, 6]],
                                    ["parity", "x", ["shl", 2, 7]]), 1)
            self.assertEqual(syntax(["shl", "x", 255], ["shl", "x", 256]), 1)
            self.assertEqual(syntax(["or", 256, "x"], ["or", 257, "x"]), 0)
            self.assertEqual(syntax(["shl", 2, 5], ["shl", 2, 6]), 0)

    def test_only_maximal_constant_blocks_count(self):
        # The inner 256 disappears when the whole constant right side folds.
        self.assertEqual(syntax(["xor", "x", ["shr", ["shl", 2, 7], 1]],
                                ["xor", "x", ["shr", ["shl", 2, 7], 0]]), 1)
        # A zero mask folds an arbitrarily wide value exactly.
        self.assertEqual(syntax(["and", ["shl", 1, 4000], 0],
                                ["or", ["shl", 1, 4000], 0]), 1)

    def test_edit_is_verified_and_names_do_not_affect_score(self):
        a, b = Rule("A", 255), Rule("B", 256)
        edit = describe_pair(a, b)["edit"]
        self.assertEqual(source_score(Rule("B", 255), Rule("A", 256), edit, 256), 1)
        with self.assertRaises(ValueError):
            source_score(a, Rule("other child", 254), edit, 256)
        with self.assertRaises(ValueError):
            source_score(a, b, {**edit, "hit": True}, 256)
        with self.assertRaises(ValueError):
            source_score(a, b, edit, True)


class RankingTests(unittest.TestCase):
    def test_permutations_do_not_depend_on_input_order_or_scores(self):
        ids = [f"{i:016x}" for i in range(6)]
        scores = {case: dict(small=0, probes=0, source=0) for case in ids}
        ranks = rank_scores(scores)
        self.assertEqual(ranks, rank_scores(dict(reversed(list(scores.items())))))
        for name in ("small", "probes", "source"):
            self.assertEqual([ranks[case][name] for case in ids], [4, 1, 3, 6, 5, 2])
        self.assertEqual([ranks[case]["random"] for case in ids], [2, 1, 6, 4, 3, 5])
        scores[ids[3]]["small"] = 9
        changed = rank_scores(scores)
        self.assertEqual(changed[ids[3]]["small"], 1)
        for name in ("probes", "source", "random"):
            self.assertTrue(all(changed[i][name] == ranks[i][name] for i in ids))

    def test_no_lineage_ids_or_extra_fields_before_the_join(self):
        case = "0000000000000000"
        row = dict(small=4, probes=0, source=0)
        for data in [{"Pair 3729": row}, {case: {**row, "hit": True}},
                     {case: {**row, "source": 2}}, {case: {**row, "small": True}}]:
            with self.subTest(data=data), self.assertRaises(ValueError):
                rank_scores(data)

    def test_family_and_edit_results_restrict_the_frozen_ranks(self):
        scores = {f"{i:016x}": dict(small=s, probes=p, source=c)
                  for i, (s, p, c) in enumerate([(2, 28, 0), (3, 26, 1), (4, 0, 0), (1, 1, 1)])}
        ranks = rank_scores(scores)
        rows = [dict(id=case, hit=i in (0, 3), probe_flag=i < 2,
                     scores=scores[case], ranks=ranks[case], family_id="AABC"[i],
                     edit_kind="operator" if i < 3 else "shift_amount")
                for i, case in enumerate(scores)]
        report = aggregate(rows, top=2)
        self.assertEqual(report, aggregate(rows[::-1], top=2))
        self.assertEqual(report["overall"], {
            "pairs": 4, "hits": 2, "top": 2,
            "top_hits": {"small": 0, "probes": 1, "source": 1, "random": 2},
            "expected_top_hits": {"small": 0, "probes": 1, "source": 1, "random": 1},
            "top_1pct": 1,
            "top_1pct_hits": {"small": 0, "probes": 1, "source": 0, "random": 1},
            "expected_top_1pct_hits": {"small": 0, "probes": 1, "source": 0.5, "random": 0.5},
            "auc": {"small": 0, "probes": 0.75, "source": 0.5, "random": 0.5},
            "probe_hits": 1, "probe_false_positives": 1,
            "source_hits": 1, "source_false_positives": 1,
        })
        operator = report["by_edit"]["operator"]
        self.assertEqual(operator["top_hits"]["small"], 0)
        self.assertEqual(operator["auc"], {"small": 0, "probes": 1, "source": 0.25, "random": 0.5})
        self.assertEqual(operator["expected_top_hits"]["source"], 0.5)
        self.assertEqual(operator["expected_top_1pct_hits"]["random"], 1 / 3)
        self.assertEqual(report["by_edit"]["shift_amount"]["auc"], dict.fromkeys(METHODS, None))
        self.assertEqual(set(report["by_family"]["A"]), {
            "pairs", "hits", "top", "top_hits", "probe_hits", "probe_false_positives",
            "source_hits", "source_false_positives",
        })
        self.assertEqual(report["by_family"]["A"]["top_hits"]["small"], 1)
        self.assertEqual(report["by_family"]["C"]["top"], 1)
        self.assertEqual(report["by_family"]["C"]["top_hits"], dict.fromkeys(METHODS, 1))
        with self.assertRaises(ValueError):
            aggregate([rows[0], rows[0]])
        with self.assertRaises(ValueError):
            aggregate(rows[1:])

    def test_expectation_and_auc_average_over_all_orders_of_a_cut_tie(self):
        rows = scored_rows([9, 4, 4, 4, 0], {0, 2})
        observed, wins, reports = [], [], []
        for middle in permutations(rows[1:4]):
            order = [rows[0], *middle, rows[-1]]
            for i, row in enumerate(order, 1):
                row["ranks"]["small"] = i
            result = aggregate(rows, top=2)["overall"]
            reports.append(result)
            labels = [row["hit"] for row in order]
            observed.append(sum(labels[:2]))
            wins.append(sum(left and not right for i, left in enumerate(labels)
                            for right in labels[i + 1:]))
            self.assertEqual(result["top_hits"]["small"], observed[-1])
        self.assertEqual(set(observed), {1, 2})
        expected = sum(observed) / len(observed)
        # Two hits versus three non-hits give six comparisons per order.
        auc = sum(wins) / (6 * len(wins))
        for report in reports:
            self.assertAlmostEqual(report["expected_top_hits"]["small"], expected)
            self.assertAlmostEqual(report["auc"]["small"], auc)
            for name in ("probes", "source", "random"):
                self.assertEqual(report["expected_top_hits"][name], 4 / 5)
                self.assertEqual(report["auc"][name], 0.5)

    def test_percent_rounds_up_independently_of_top(self):
        for size, count in [(100, 1), (101, 2)]:
            with self.subTest(size=size):
                rows = scored_rows(range(size, 0, -1), {1})
                report = aggregate(rows, top=0)["overall"]
                self.assertEqual(report["expected_top_hits"], dict.fromkeys(METHODS, 0))
                self.assertEqual(report["top_1pct"], count)
                self.assertEqual(report["top_1pct_hits"]["small"], count - 1)
                self.assertEqual(report["expected_top_1pct_hits"]["small"], count - 1)
                self.assertAlmostEqual(report["expected_top_1pct_hits"]["probes"], count / size)

    def test_probe_overlap_uses_global_cut_before_removing_flags(self):
        rows = scored_rows([2] * 99 + [1] * 3 + [0], set())
        for row in rows:
            rank = row["ranks"]["small"]
            row.update(number=200 - rank, hit=rank in (1, 3, 100, 101, 102),
                       probe_flag=rank in (1, 102, 103))
        # Flagged rank 1 consumes a slot. Rank 101 stays outside even though
        # it is a probe miss. Two of the three tied rows could add a hit.
        self.assertEqual(probe_overlap(rows), {
            "small_top": 100, "probe_missed_hits": 3, "extra_hits": 2,
            "expected_extra_hits": 1 + 2 / 3,
            "extra_pairs": [{"number": 197, "small_rank": 3}, {"number": 100, "small_rank": 100}],
            "union_pairs": 102, "union_hits": 4,
        })

    def test_empty_and_single_class_groups_have_no_auc(self):
        for values, hits in [([], set()), ([2, 1], set()), ([2, 1], {0, 1})]:
            with self.subTest(values=values, hits=hits):
                report = aggregate(scored_rows(values, hits))["overall"]
                self.assertEqual(report["auc"], dict.fromkeys(METHODS, None))
                self.assertEqual(report["expected_top_hits"], dict.fromkeys(METHODS, len(hits)))
                self.assertEqual(report["top_1pct"], min(1, len(values)))
                self.assertEqual(report["expected_top_1pct_hits"],
                                 dict.fromkeys(METHODS, min(1, len(hits))))
