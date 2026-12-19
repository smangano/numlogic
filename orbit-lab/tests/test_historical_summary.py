"""Replay every saved comparison directly from the notebook's offline fixture."""

import json
from pathlib import Path
import unittest

from orbitlab import Rule
from orbitlab.historical import FINGERPRINTS, FULL, KINDS, QUICK
from orbitlab.historical_evidence import evidence, follow_up, screen
from orbitlab.historical_reference import PINS
from orbitlab.manifest import digest


class HistoricalSummaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[1] / "wolfram" / "historical.json"
        cls.data = json.loads(path.read_text(encoding="utf-8"))
        cls.rows = {r["number"]: r for r in cls.data["rows"]}

    def test_full_fixture(self):
        doc = self.data
        self.assertEqual(doc["format"], "orbit-lab.historical.v1")
        self.assertIs(doc["verified"], True)
        self.assertEqual(doc["manifest"]["reference_sha256"], PINS)
        self.assertEqual(doc["records_sha256"], FINGERPRINTS["full"]["records"])
        self.assertEqual(digest(doc["probes"]), FINGERPRINTS["full"]["probes"])
        self.assertEqual((doc["counts"], doc["quick"], doc["followup_counts"]), (FULL, QUICK, KINDS))
        self.assertEqual(len(doc["rows"]), 82)
        self.assertEqual(list(self.rows), sorted(set(self.rows)))
        self.assertEqual(len({r["comparison"]["pair"]["pair_id"] for r in doc["rows"]}), 82)
        self.assertEqual(sum(doc["rejections"].values()) + FULL["eligible"], FULL["proposals"])

    def test_replay_without_generating_population(self):
        for row in self.data["rows"]:
            with self.subTest(pair=row["number"]):
                pair = row["comparison"]["pair"]
                exprs = [Rule(side, pair[side]["expr"]).expr for side in ("parent", "child")]
                record, revisit = screen(row["number"], row["proposal"], *exprs)
                history = follow_up(row["number"], *revisit)[1] if revisit else None
                self.assertEqual(evidence(record, history), row)

    def test_both_false_positives_and_all_filtered_cases(self):
        self.assertEqual({i: [r["comparison"][s]["minimum_failure"] for s in ("parent", "child")]
                          for i, r in self.rows.items() if not r["hit"]},
                         {2571: ["2285", "325"], 19093: ["2558", "3967"]})
        histories = {i: r["followup"] for i, r in self.rows.items() if r["followup"]}
        self.assertEqual(list(histories), [3533, 3729, 5638, 13991, 15043, 15761, 16813, 17145, 19737])
        self.assertEqual(sum(sum(h["observations"].values()) for h in histories.values()), 522)
        self.assertEqual(histories[17145]["observations"], {"repetition": 19, "descent": 1})
        self.assertEqual(histories[15761]["first"]["period"], 1)
        self.assertFalse(self.rows[15761]["fixed"])
        self.assertEqual(histories[16813]["first"]["ticks"], 33)
        self.assertEqual(histories[16813]["latest_descent"], 78)
        self.assertEqual(histories[5638]["latest_descent"], 86)
        self.assertEqual([i for i, h in histories.items() if h["passes_1000"]], [5638, 16813])
        self.assertEqual([h["growth_argument"]["seed"] for h in histories.values() if h["growth_argument"]],
                         [1225, 504])
