"""Public controls for the fixed searches. No task or archive lookup in the driver."""

from collections import Counter
from copy import deepcopy
import json
import unittest
from unittest.mock import patch

from oel import fixed
from oel.scanner import orbit


def scanner(code):
    return tuple(divmod(code // 6**i % 6, 2) for i in range(6))


class FixedTests(unittest.TestCase):
    def test_schedule(self):
        items = list(fixed.schedule())
        self.assertEqual(Counter(k for k, _ in items), dict(width=2, corrected=3, weighted=540))
        self.assertEqual(len(set(map(json.dumps, items))), len(items))
        self.assertEqual([a["gap"] for _, a in items[:2]], [3, 4])
        self.assertEqual([a["depth"] for _, a in items[2:5]], [1, 3, 5])
        self.assertEqual(items[5][1]["weights"], [1, 1])
        self.assertEqual(items[-1][1], dict(weights=[3]*4, delay=2, gap=2,
                                           first=[], last=[], extra=0))

    def test_width_endpoints_against_direct_iteration(self):
        for code in (7998, 2574, 2457, 1710, 20918, 29127):
            rows = scanner(code)
            for gap in (3, 4):
                machine = fixed._width(rows, delay=3, gap=gap, floor=6)
                for x in [*range(128), 1316, (1 << 200) + 71, (1 << 200) - 1]:
                    state = machine.initial
                    for i in range(x.bit_length()):
                        state = machine.advance(state, (x >> i) & 1, False)
                    values = orbit(rows, x, 3 + gap)
                    bad = values[-1].bit_length() > max(6, values[3].bit_length())
                    self.assertEqual(machine.fails(state), bad, (code, gap, x))

    def test_width_and_correction_replay(self):
        for code, kind in ((7998, "width"), (2574, "corrected")):
            rows = scanner(code)
            result = fixed.search(rows, 60)
            self.assertEqual(result["verdict"], "verified")
            attempt = json.loads(json.dumps(result["attempts"][-1]))
            self.assertEqual(attempt["kind"], kind)
            with patch.object(fixed, "_produce", side_effect=AssertionError):
                self.assertEqual(fixed.replay(rows, attempt), "finite")
                with self.assertRaises(ValueError):
                    fixed.replay(scanner(20918), attempt)
            proof = attempt["evidence"]
            if kind == "corrected":
                self.assertEqual(len(result["attempts"]), 3)
                damaged = deepcopy(attempt)
                damaged["evidence"]["nodes"].pop()
                with self.assertRaisesRegex(ValueError, "missing correction successor"):
                    fixed.replay(rows, damaged)
                for row in proof["automaton"]:
                    row[2] = 0
            else:
                proof["edges"].pop()
            with self.assertRaises(ValueError):
                fixed.replay(rows, attempt)

    def test_lean_weighted(self):
        result = fixed.search(scanner(2457), 120)
        self.assertEqual(result["verdict"], "verified")
        proof = result["attempts"][-1]
        self.assertEqual((proof["kind"], proof["checker"]), ("weighted", "lean"))
        self.assertEqual(proof["args"]["weights"], [2, 1])
        self.assertGreater(proof["checking_ms"], 0)
        self.assertGreaterEqual(result["cpu_ms"], proof["checking_ms"])

    def test_escape_controls_never_pass(self):
        for code in (20918, 29127):
            result = fixed.search(scanner(code), 60)
            self.assertEqual(result["verdict"], "exhausted")
            self.assertEqual(len(result["attempts"]), 545)
            for attempt in result["attempts"]:
                self.assertIn(attempt["verdict"], ("refuted", "unsupported"))

    def test_single_clock_rejects_late_proofs(self):
        rows = scanner(7998)
        for budget in (-1, True, float("inf"), float("nan")):
            with self.assertRaises(ValueError):
                fixed.search(rows, budget)
        self.assertEqual(fixed.search(rows, 0)["attempts"], [])
        now = 0

        def slow_replay(*_):
            nonlocal now
            now += 2
            return "finite"

        with patch.object(fixed, "cpu", lambda: now), patch.object(fixed, "_fresh", slow_replay):
            result = fixed.search(rows, 1)
        self.assertEqual(result["verdict"], "timeout")
        self.assertEqual(result["overrun_ms"], 1000)
        self.assertEqual(result["attempts"][0]["verdict"], "timeout")
        self.assertEqual(result["attempts"][0]["checking_ms"], 2000)
        self.assertEqual(len(result["attempts"]), 1)
