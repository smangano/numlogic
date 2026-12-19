"""The historical bounded check must agree with the exact driver."""

import unittest
from pathlib import Path

from orbitlab import GeneratorConfig, Rule, analyze, generate_pair
from orbitlab.historical_sweep import first_miss, misses


LAB = Path(__file__).resolve().parents[1]


class HistoricalSweepTests(unittest.TestCase):
    def test_generated_neighbors_against_analyzer(self):
        config = GeneratorConfig.from_json((LAB / "configs/demo.json").read_text(encoding="utf-8"))
        seeds = [2, 3, 7, 15, 33, 254, 255, 256, 257, 504, 561, 4094, 4095]
        for index in range(64):
            for rule in generate_pair(config, index):
                with self.subTest(rule=rule):
                    answers = [analyze(rule.step, seed, 32).answer for seed in seeds]
                    self.assertNotIn("unknown", answers)
                    expected = [seed for seed, answer in zip(seeds, answers) if answer == "no"]
                    self.assertEqual(list(misses(rule.expr, seeds)), expected)

    def test_order_duplicates_and_deadline(self):
        expr = Rule.from_json((LAB / "examples/16813.json").read_text(encoding="utf-8")).expr
        seeds = [4009, 561, 2, 4009]
        self.assertEqual(list(misses(expr, iter(seeds))), [4009, 561, 4009])
        self.assertEqual(list(misses(expr, seeds, 33)), [4009, 4009])
        self.assertEqual(list(misses(expr, seeds, 78)), [])
        self.assertEqual(first_miss(expr, 2, 4096), 561)
        self.assertEqual(first_miss(expr, 2, 4096, 64), 4009)
        self.assertIsNone(first_miss(expr, 2, 4009, 64))
        self.assertEqual(first_miss(expr, 4011, 4096, 64), 4011)

    def test_bounds_and_repeat(self):
        self.assertIsNone(first_miss("x", 2, 2))
        self.assertEqual(first_miss("x", 2, 4096), 2)
        self.assertEqual(first_miss(1, 2, 256, 0), 2)
        self.assertIsNone(first_miss(1, 2, 256, 1))
        self.assertEqual(first_miss(2, 2, 256, 1), 2)
        expr = Rule("maximum shifts", ["shl", ["shl", ["shl", "x", 7], 7], 7]).expr
        self.assertEqual(first_miss(expr, 4095, 4096, 64), 4095)
        self.assertEqual(first_miss(("parity", 3, ("shr", "x", 7)), 2, 256, 1), 3)
