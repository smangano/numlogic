"""Independent checks on the completed M15 comparison."""
import json
import unittest

import audit_m15 as audit
import m15


class AuditTests(unittest.TestCase):
    def test_prefixes_include_empty_and_stop_at_first_repeat(self):
        self.assertEqual(audit.prefix_prices([(1, 2, -2), (2, 1, 2), (3, 2, 1)]),
                         {1: 0, 2: 2, 3: 3})
        with self.assertRaisesRegex(ValueError, "positive cycle"):
            audit.prefix_prices([(1, 2, -1), (2, 1, 2)])
        for malformed in ([(1, 2, 1)], [(1, 1, 0), (1, 1, -1)]):
            with self.assertRaisesRegex(ValueError, "successor"):
                audit.prefix_prices(malformed)

    def test_all_wins_match_the_minimum_on_active_rows_only(self):
        least = audit.prefix_prices(audit.EDGES)
        self.assertEqual((len(least), sum(x > 0 for x in least.values()), max(least.values())),
                         (120, 86, 7))
        winners = [r["certificate"]["prices"] for r in json.loads(m15.DEFAULT.read_text())["runs"]
                   if r["success"]]
        self.assertEqual(len(winners), 26)
        self.assertEqual(len(set(map(tuple, winners))), 2)
        for prices in winners:
            self.assertEqual({k: v for k, v in zip(audit.KEYS, prices) if k in least}, least)
        self.assertTrue(audit.accepts([x + 3 for x in winners[0]]))

    def test_histograms_keep_masks_separate(self):
        data = json.loads(m15.DEFAULT.read_text())
        histograms = json.loads(m15.DEFAULT.with_name("histograms.json").read_text())
        result = audit.feature_counts(data, histograms[::-1])
        evolution = result["runs", "evolution"]
        self.assertEqual((evolution["attempts"], evolution["feature"], evolution["priced_feature"]),
                         (371834, 5454, 25))
        self.assertEqual(result["audits", "evolution"]["attempts"], 44505)
        self.assertEqual(result["runs", "fresh_random"]["feature"], 89675)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            audit.feature_counts(data, histograms + histograms[:1])
        with self.assertRaisesRegex(ValueError, "mismatched"):
            audit.feature_counts(data, histograms[:-1])
