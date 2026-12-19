"""Generation stays independent of observation and produces a replayable edit."""

import json
import unittest
from dataclasses import replace
from pathlib import Path

from orbitlab.generator import GeneratorConfig, generate_pair, sample_starts
from orbitlab.pairs import describe_pair, replay_edit


DEMO = (Path(__file__).resolve().parents[1] / "configs" / "demo.json").read_text(encoding="utf-8")


class GeneratorTests(unittest.TestCase):
    def setUp(self):
        self.config = GeneratorConfig.from_json(DEMO)

    def test_demo_round_trip_and_independent_index(self):
        self.assertEqual(self.config.to_dict(), json.loads(DEMO))
        parent, child = generate_pair(self.config)
        self.assertEqual(parent.expr, ("and", ("add", ("add", "x", 4), 7), "x"))
        self.assertEqual(child.expr, ("and", ("add", ("xor", "x", 4), 7), "x"))
        doc = self.config.to_dict()
        doc["weights"] = dict(reversed(list(doc["weights"].items())))
        other = GeneratorConfig.from_json(json.dumps(doc))
        self.assertEqual(generate_pair(other, 7), generate_pair(self.config, 7))
        self.assertEqual(generate_pair(other, 0), (parent, child))
        doc["weights"].clear()
        self.assertEqual(self.config.to_dict(), json.loads(DEMO))

    def test_streams_do_not_advance_one_another(self):
        clone = replace(self.config, observation_seed=33)
        original = [generate_pair(self.config, i) for i in range(4)]
        for i, expected in enumerate(original):
            sample = sample_starts(clone, 16, 5, index=i)
            self.assertEqual(len(set(sample)), 5)
            self.assertTrue(all(2 <= n < 16 for n in sample))
            self.assertEqual(generate_pair(clone, i), expected)
            self.assertEqual(sample_starts(clone, 16, 5, index=i), sample)
        self.assertNotEqual(sample_starts(clone, 16, 5), sample_starts(self.config, 16, 5))
        different_edit = generate_pair(replace(self.config, edit_seed=13))
        self.assertEqual(different_edit[0], original[0][0])
        self.assertNotEqual(different_edit[1], original[0][1])

    def test_only_permitted_edits_at_inclusive_range_bounds(self):
        for kind, weights, depth in [
            ("operator", {"x": 1, "and": 1, "add": 1}, 1),
            ("shift_direction", {"x": 1, "shr": 1, "shl": 1}, 1),
            ("shift_amount", {"x": 1, "shr": 1}, 1),
            ("literal", {"x": 2**53 - 1, "literal": 1}, 0),
        ]:
            with self.subTest(kind=kind):
                config = replace(self.config, weights=weights, edits=[kind], max_depth=depth,
                                 literal_range=(0, 1), shift_range=(65535, 65536))
                a, b = generate_pair(config)
                edit = describe_pair(a, b)["edit"]
                self.assertEqual(edit["kind"], kind)
                self.assertEqual(replay_edit(a, edit, b.name), b)
                if kind == "literal":
                    self.assertEqual({a.expr, b.expr}, {0, 1})
                elif kind == "shift_amount":
                    self.assertEqual({a.expr[2], b.expr[2]}, {65535, 65536})

    def test_rare_required_edit_below_parity(self):
        config = replace(self.config, weights={"x": 1, "parity": 2**53 - 1, "shr": 1},
                         edits=["shift_amount"], max_depth=3)
        parent, child = generate_pair(config)
        self.assertEqual(parent.expr[0], "parity")
        edit = describe_pair(parent, child)["edit"]
        self.assertEqual(edit["kind"], "shift_amount")
        self.assertEqual(replay_edit(parent, edit, child.name), child)

    def test_invalid_configs(self):
        for key, value in [
            ("format", "orbit-lab.generator.v2"), ("unknown", 1), ("seed", True),
            ("observation_seed", -1), ("edit_seed", 2**53), ("max_depth", 11),
            ("weights", []), ("weights", {"x": 1}), ("weights", {"add": 2, "and": 3}),
            ("weights", {"literal": 2, "eval": 1}), ("weights", {"literal": 1.5}),
            ("weights", {"literal": 0}), ("weights", {"literal": True}),
            ("literal_range", [0, 2**53]), ("shift_range", [1, 65537]),
            ("shift_range", [1]), ("literal_range", [5, 4]), ("literal_range", "17"),
            ("edits", []), ("edits", [None]), ("edits", ["operator", "operator"]),
        ]:
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                GeneratorConfig.from_json(json.dumps({**self.config.to_dict(), key: value}))
        for text in [DEMO.replace('"seed": 3', '"seed": -0'),
                     DEMO.replace('"x": 6', '"x": 6, "x": 2'), "[]", "{", "[" * 2000]:
            with self.assertRaises(ValueError):
                GeneratorConfig.from_json(text)
        with self.assertRaisesRegex(ValueError, "no legal edit"):
            replace(self.config, literal_range=[1, 1], edits=["literal"])

    def test_invalid_indices_and_sampling_budgets(self):
        self.assertEqual(sample_starts(self.config, 2, 0), [])
        for index in (True, -1, 2**53):
            with self.assertRaises(ValueError):
                generate_pair(self.config, index)
            with self.assertRaises(ValueError):
                sample_starts(self.config, 4, 2, index=index)
        for cutoff, count in [(1, 0), (2, 1), (3, 2), (4, -1), (10**6, 10**6 - 2)]:
            with self.assertRaises(ValueError):
                sample_starts(self.config, cutoff, count)
