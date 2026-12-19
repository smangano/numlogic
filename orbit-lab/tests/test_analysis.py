"""Bounded answers, first events and exact prefixes for M02."""

import unittest
from itertools import product
from pathlib import Path

from orbitlab import Descent, Repetition, Rule, analyze


def example(name):
    path = Path(__file__).resolve().parents[1] / "examples" / f"{name}.json"
    return Rule.from_json(path.read_text(encoding="utf-8"))


class AnalysisTests(unittest.TestCase):
    def test_deadline_is_inclusive_and_horizon_is_independent(self):
        step = example("shortcut").step
        miss = analyze(step, 3, 3)
        self.assertEqual((miss.answer, miss.stop_reason, miss.witness), ("no", "horizon", None))
        self.assertEqual(miss.states, (3, 5, 8, 4))
        later = analyze(step, 3, 3, horizon=10)
        on_time = analyze(step, 3, 4)
        self.assertEqual((later.answer, on_time.answer), ("no", "yes"))
        for report in (later, on_time):
            self.assertEqual(report.states, (3, 5, 8, 4, 2))
            self.assertEqual(report.witness, Descent(4, 2))

    def test_bit_five_control_as_a_step_function(self):
        def bit_five(x):
            return 1 if x & 32 else x + 1

        report = analyze(bit_five, 64, 32, horizon=40)
        self.assertEqual(report.answer, "no")
        self.assertEqual(report.states[32:], (96, 1))
        self.assertEqual(report.witness, Descent(33, 1))
        self.assertEqual(analyze(bit_five, 64, 33).answer, "yes")

    def test_repeat_records_first_entry_and_period(self):
        for step, seed, states, entry in [
            (lambda x: x, 7, (7, 7), 0),
            (Rule("tail", ["parity", 4, 3]).step, 2, (2, 3, 4, 3), 1),
            (example("15043").step, 1466,
             (1466, 2912, 5794, 11768, 23206, 47008, 92932, 187735, 1466), 0),
        ]:
            with self.subTest(seed=seed):
                report = analyze(step, seed, 64)
                self.assertEqual((report.answer, report.stop_reason), ("no", "repetition"))
                self.assertEqual(report.states, states)
                self.assertEqual(report.witness, Repetition(len(states) - 1, states[entry], entry))
                self.assertEqual(report.witness.period, len(states) - 1 - entry)

    def test_budget_before_at_and_after_deadline(self):
        step = example("3729-a").step
        for bits, tick, answer in [(10, 2, "unknown"), (11, 3, "no"), (12, 4, "no")]:
            with self.subTest(bits=bits):
                report = analyze(step, 504, 3, horizon=5, max_bits=bits)
                self.assertEqual((report.answer, report.ticks), (answer, tick))
                self.assertEqual(report.last_state, 504 << tick)
                self.assertEqual((report.stop_reason, report.witness), ("bit_limit", None))

    def test_zero_tick_stops_make_no_step_calls(self):
        def unexpected_step(x):
            self.fail(f"unexpected step from {x}")

        for deadline, bits, answer, reason in [
            (0, 3, "no", "horizon"), (0, 2, "no", "bit_limit"), (1, 2, "unknown", "bit_limit"),
        ]:
            with self.subTest(deadline=deadline, bits=bits):
                report = analyze(unexpected_step, 7, deadline, max_bits=bits)
                self.assertEqual((report.answer, report.stop_reason), (answer, reason))
                self.assertEqual((report.states, report.ticks), ((7,), 0))

    def test_step_guard_allows_a_stop_on_the_last_permitted_tick(self):
        increment = Rule("increment", ["add", "x", 1])
        self.assertEqual(analyze(increment.step, 7, 1, max_steps=1).stop_reason, "horizon")
        self.assertEqual(analyze(increment.step, 7, 2, max_steps=1, max_bits=3).answer, "unknown")
        self.assertEqual(analyze(lambda x: x, 7, 100, max_steps=1).stop_reason, "repetition")
        with self.assertRaisesRegex(ValueError, "more than 0 steps"):
            analyze(lambda _: self.fail("called past guard"), 7, 10, max_steps=0)

    def test_events_agree_with_fixed_length_traces(self):
        # Compute complete M01 histories independently of the analyzer's early exits.
        for rule, seed, deadline, horizon, bits, tick, reason in [
            (example("shortcut"), 3, 4, 4, 4, 4, "descent"),
            (example("5638"), 1008, 64, 96, 54, 86, "descent"),
            (example("15043"), 1466, 64, 64, 64, 8, "repetition"),
            (Rule("tail", ["parity", 4, 3]), 2, 3, 3, 4, 3, "repetition"),
            (example("3729-a"), 504, 4, 6, 10, 2, "bit_limit"),
            (example("3729-b"), 504, 1, 6, 9, 1, "descent"),
            (example("3533"), 1225, 5, 8, 64, 8, "horizon"),
        ]:
            with self.subTest(rule=rule.name):
                trace = rule.trace(seed, horizon)
                report = analyze(rule.step, seed, deadline, horizon=horizon, max_bits=bits)
                self.assertEqual((report.ticks, report.stop_reason), (tick, reason))
                self.assertEqual(report.states, tuple(trace[:tick + 1]))
                if reason == "descent":
                    self.assertEqual(report.witness, Descent(tick, trace[tick]))
                    self.assertGreaterEqual(min(trace[:tick]), seed)
                elif reason == "repetition":
                    self.assertEqual(report.witness, Repetition(tick, trace[tick], trace.index(trace[tick])))
                    self.assertEqual(len(set(trace[:tick])), tick)
                else:
                    self.assertIsNone(report.witness)

    def test_all_four_state_maps_against_complete_histories(self):
        # Five states in each history guarantee a repeat, even if observation
        # would have stopped earlier. Read event times off the whole history.
        for table in product(range(4), repeat=4):
            for seed in range(4):
                xs = [seed]
                for _ in range(4):
                    xs.append(table[xs[-1]])
                descent = next((i for i, x in enumerate(xs) if x < seed), len(xs))
                repeat = next(i for i, x in enumerate(xs) if x in xs[:i])
                for bits in (1, 2, 3):
                    limit = next((i for i, x in enumerate(xs) if x >= 2**bits), len(xs))
                    for horizon in range(5):
                        end = min(horizon, descent, repeat, limit)
                        for deadline in range(horizon + 1):
                            expected = "yes" if descent <= deadline else "no"
                            if limit < min(deadline, descent):
                                expected = "unknown"
                            report = analyze(table.__getitem__, seed, deadline,
                                             horizon=horizon, max_bits=bits)
                            case = (table, seed, deadline, horizon, bits)
                            self.assertEqual(report.states, tuple(xs[:end + 1]), case)
                            self.assertEqual(report.answer, expected, case)

    def test_reject_invalid_inputs_and_step_results(self):
        def identity(x):
            return x

        for value in (True, -1, 1.5, "2"):
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    analyze(identity, value, 1)
                with self.assertRaises(ValueError):
                    analyze(identity, 1, value)
                with self.assertRaises(ValueError):
                    analyze(identity, 1, 1, horizon=value)
                with self.assertRaises(ValueError):
                    analyze(identity, 1, 1, max_bits=value)
                with self.assertRaises(ValueError):
                    analyze(identity, 1, 1, max_steps=value)
                with self.assertRaisesRegex(ValueError, "step result"):
                    analyze(lambda _: value, 1, 1)
        with self.assertRaisesRegex(ValueError, "callable"):
            analyze(None, 0, 0)
        with self.assertRaisesRegex(ValueError, "horizon"):
            analyze(identity, 1, 2, horizon=1)
        with self.assertRaisesRegex(ValueError, "max_bits"):
            analyze(identity, 1, 2, max_bits=0)
