"""M07 witness replay, separated seed and sweep answers, and proof scope."""

from copy import deepcopy
from decimal import Decimal
import json
import unittest
from unittest.mock import patch

from orbitlab.explanations import HISTORY, explain, verify


class WitnessTests(unittest.TestCase):
    def test_15043_includes_the_closing_transition(self):
        doc = explain(15043)
        self.assertEqual(doc["proposal"], 107716)
        self.assertEqual(doc["pair"]["edit"]["path"], [2, 2, 1, 2])
        trace, neighbor = doc["traces"]
        self.assertEqual((trace["side"], neighbor["side"]), ("parent", "child"))
        self.assertEqual((trace["stop_reason"], trace["answer"]), ("repetition", "no"))
        self.assertEqual(trace["cycle"], {"entry_tick": 0, "period": 8})
        values = [1466, 2912, 5794, 11768, 23206, 47008, 92932, 187735, 1466]
        self.assertEqual(trace["states"], [
            {"tick": i, "value": str(x), "binary": format(x, "b")} for i, x in enumerate(values)
        ])
        self.assertTrue(verify(doc))

    def test_reject_changed_evidence_even_when_encodings_agree(self):
        original = explain(15043)
        for path, change in [
            (("traces", 0, "states", 7), {"value": "187736", "binary": format(187736, "b")}),
            (("traces", 0, "states", 8), {"binary": "0"}),
            (("traces", 0, "states", 0), {"tick": False}),
            (("traces", 0, "cycle"), {"period": 4}),
            (("traces", 0), {"ticks": 8.0}),
            (("traces", 0), {"deadline": 64}),
            (("sweeps", 1), {"parent": None}),
            (("pair", "edit"), {"after": 7}),
            (("pair", "parent"), {"expr": "x"}),
            ((), {"replay": "untrusted command"}),
        ]:
            doc = deepcopy(original)
            target = doc
            for key in path:
                target = target[key]
            target.update(change)
            with self.subTest(path=path, change=change), self.assertRaises(ValueError):
                verify(doc)

    def test_false_positive_keeps_both_failures_and_nonzero_cycle_entry(self):
        doc = explain(19093)
        self.assertEqual(doc["sweeps"][0], {"deadline": 32, "parent": 2558, "child": 3967})
        first, _, _, last = doc["traces"]
        self.assertEqual((first["seed"], last["seed"]), (2558, 3967))
        self.assertEqual(first["cycle"], {"entry_tick": 14, "period": 20})
        self.assertEqual(first["states"][34]["value"], first["states"][14]["value"])
        self.assertEqual(last["cycle"], {"entry_tick": 0, "period": 1})

    def test_5638_late_descent_preserves_original_miss(self):
        doc = explain(5638)
        self.assertEqual([s["parent"] for s in doc["sweeps"]], [1008, 1008, None])
        trace = doc["traces"][0]
        self.assertEqual((trace["deadline"], trace["answer"], trace["stop_reason"]), (32, "no", "descent"))
        self.assertEqual(len(trace["states"]), 87)
        self.assertTrue(all(int(s["value"]) >= 1008 for s in trace["states"][:-1]))
        self.assertEqual(trace["states"][-1], {"tick": 86, "value": "0", "binary": "0"})

    def test_16813_the_64_tick_miss_changes_seed(self):
        doc = explain(16813)
        self.assertEqual(doc["sweeps"], [
            {"deadline": d, "parent": None, "child": seed}
            for d, seed in [(32, 561), (64, 4009), (1000, None)]
        ])
        self.assertEqual([(t["seed"], t["side"], t["ticks"], t["states"][-1]["value"])
                          for t in doc["traces"]], [
            (561, "parent", 1, "0"), (561, "child", 33, "166"),
            (4009, "parent", 1, "0"), (4009, "child", 78, "1447"),
        ])

    def test_growth_sources_are_optional_and_bound_to_the_observed_side(self):
        for number, seed, ticks, kind, checker in [
            (3729, 504, 3992, "checked_doubling", "orbitlab.historical_evidence.certifies_3729_doubling"),
            (3533, 1225, 998, "checked_blocks", "orbitlab.historical_evidence.certifies_3533_blocks"),
        ]:
            with self.subTest(number=number):
                doc = explain(number)
                parent, child = doc["traces"]
                self.assertIsNone(parent["proof"])
                self.assertEqual((child["seed"], child["stop_reason"], child["ticks"]),
                                 (seed, "bit_limit", ticks))
                self.assertEqual(doc["sweeps"][-1]["child"], seed)
                states = child["states"]
                self.assertEqual([s["tick"] for s in states], [*range(9), 32, 64, ticks - 1, ticks])
                self.assertLessEqual(len(states[-2]["binary"]), 4000)
                self.assertGreater(len(states[-1]["binary"]), 4000)
                for s in states:
                    t = s["tick"]
                    bits = "111111" + "0" * (3 + t) if number == 3729 else "10011001" + "1" * (4 * t) + "001"
                    self.assertEqual((s["binary"], s["value"]), (bits, str(Decimal(int(bits, 2)))))
                proof = child["proof"]
                self.assertEqual((proof["kind"], proof["checker"]), (kind, checker))
                self.assertTrue(proof["source"] and proof["hypotheses"] and proof["argument"])
                self.assertTrue(verify(doc))
                proof["source"] = ""
                with self.assertRaises(ValueError):
                    verify(doc)
                child["proof"] = None
                doc["replay"] += " --no-proof"
                self.assertEqual(explain(number, include_proof=False), doc)
                self.assertTrue(verify(doc))

    def test_missing_reference_drops_only_the_claim_and_changed_inputs_fail(self):
        history = json.loads(HISTORY.read_text(encoding="utf-8"))
        row = next(r for r in history["rows"] if r["number"] == 3533)
        expected = explain(3533, include_proof=False)
        # The original edit and proposal are pinned. Prior verdicts are not evidence.
        del row["followup"]["growth_argument"]
        row["followup"]["passes_1000"] = True
        with patch("orbitlab.explanations.HISTORY") as file:
            file.read_text.return_value = json.dumps(history)
            self.assertEqual(explain(3533), expected)
            row["proposal"] += 1
            file.read_text.return_value = json.dumps(history)
            with self.assertRaises(ValueError):
                explain(3533)

    def test_bit_limit_cannot_supply_a_missing_certificate(self):
        trace = explain(488)["traces"][1]
        self.assertEqual(trace["stop_reason"], "bit_limit")
        self.assertIsNone(trace["proof"])
        for n, name in [(3729, "certifies_3729_doubling"), (3533, "certifies_3533_blocks")]:
            with patch("orbitlab.historical_evidence." + name, return_value=False):
                unchecked = explain(n)["traces"][1]
            self.assertEqual(unchecked, explain(n, include_proof=False)["traces"][1])

    def test_reject_invalid_inputs(self):
        with self.assertRaises(ValueError):
            explain(3729, include_proof=1)
        for number in (True, 15043.0, "15043", 1):
            with self.subTest(number=number), self.assertRaises(ValueError):
                explain(number)
        for doc in (None, [], {}, {"number": 15043, "traces": []}):
            with self.subTest(doc=doc), self.assertRaises(ValueError):
                verify(doc)
