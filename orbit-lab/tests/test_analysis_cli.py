"""Exercise the public analysis report and its optional M01 trace."""

import json
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]


def command(*args):
    return subprocess.run(
        [sys.executable, "-B", "-m", "orbitlab", *args],
        cwd=ROOT, capture_output=True, encoding="utf-8", timeout=10,
    )


class AnalysisCommandTests(unittest.TestCase):
    def report(self, *args):
        result = command("analyze", *args)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        return json.loads(result.stdout)

    def test_default_horizon_and_summary_format(self):
        report = self.report("examples/shortcut.json", "--seed", "3", "--deadline", "3")
        self.assertEqual(report, {
            "format": "orbit-lab.analysis.v1", "rule": "Shortcut Collatz", "seed": "3",
            "deadline": 3, "horizon": 3, "max_bits": 8192, "answer": "no",
            "stop_reason": "horizon", "ticks": 3, "last_state": "4", "witness": None,
        })

    def test_wolfram_invocation_keeps_deadline_and_embeds_exact_trace(self):
        path = "examples/5638.json"
        report = self.report("--seed", "1008", "--deadline", "64", "--horizon", "96",
                             "--max-bits", "8192", "--include-trace", "--", path)
        self.assertEqual((report["deadline"], report["horizon"], report["answer"]), (64, 96, "no"))
        self.assertEqual((report["stop_reason"], report["ticks"]), ("descent", 86))
        self.assertEqual(report["witness"], {"kind": "descent", "tick": 86, "value": "0"})
        trace = command("trace", path, "--seed", "1008", "--steps", "86")
        self.assertEqual(trace.returncode, 0, trace.stderr)
        self.assertEqual(report["trace"], json.loads(trace.stdout))

    def test_repetition_before_deadline(self):
        report = self.report("examples/15043.json", "--seed", "1466", "--deadline", "64")
        self.assertEqual((report["answer"], report["stop_reason"], report["ticks"]),
                         ("no", "repetition", 8))
        self.assertEqual(report["witness"], {
            "kind": "repetition", "tick": 8, "value": "1466", "entry_tick": 0, "period": 8,
        })

    def test_bit_limit_keeps_the_first_oversized_state(self):
        for deadline, answer in [("1", "no"), ("2", "no"), ("3", "unknown")]:
            with self.subTest(deadline=deadline):
                report = self.report(
                    "examples/3729-a.json", "--seed", "504", "--deadline", deadline,
                    "--horizon", "4", "--max-bits", "10", "--include-trace",
                )
                self.assertEqual((report["answer"], report["stop_reason"]), (answer, "bit_limit"))
                self.assertIsNone(report["witness"])
                self.assertEqual((report["max_bits"], report["ticks"], report["last_state"]),
                                 (10, 2, "2016"))
                self.assertEqual(report["trace"]["states"], ["504", "1008", "2016"])

    def test_decimal_strings_beyond_python_digit_limit(self):
        seed, half = "2" + "0" * 5000, "1" + "0" * 5000
        args = ["examples/shortcut.json", "--seed", seed, "--deadline", "1", "--include-trace"]
        limited = self.report(*args)
        self.assertEqual((limited["answer"], limited["stop_reason"], limited["ticks"]),
                         ("unknown", "bit_limit", 0))
        self.assertEqual(limited["trace"]["states"], [seed])
        report = self.report(*args, "--max-bits", "20000")
        self.assertEqual((report["answer"], report["seed"], report["last_state"]),
                         ("yes", seed, half))
        self.assertEqual(report["witness"], {"kind": "descent", "tick": 1, "value": half})
        self.assertEqual(report["trace"]["states"], [seed, half])

    def test_counter_boundary_is_independent_of_state_width(self):
        report = self.report("examples/shortcut.json", "--seed", str(2**100),
                             "--deadline", str(2**53 - 1))
        self.assertEqual(report["deadline"], 2**53 - 1)
        self.assertEqual((report["ticks"], report["last_state"]), (1, str(2**99)))

    def test_step_guard_does_not_shorten_the_horizon(self):
        args = ["examples/shortcut.json", "--seed", "3", "--deadline", "3", "--horizon", "96"]
        result = command("analyze", *args, "--max-steps", "3")
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("more than 3 steps", result.stderr)
        report = self.report(*args, "--max-steps", "4")
        self.assertEqual((report["answer"], report["horizon"], report["ticks"]), ("no", 96, 4))
        self.assertEqual(report["witness"]["kind"], "descent")

    def test_invalid_requests_leave_stdout_empty(self):
        for options in [
            ["--seed", "3"], ["--seed", "-1", "--deadline", "2"],
            ["--seed", "3", "--deadline", "1.5"],
            ["--seed", "3", "--deadline", "2", "--horizon", "1"],
            ["--seed", "3", "--deadline", "2", "--max-bits", "0"],
            ["--seed", "3", "--deadline", str(2**53)],
        ]:
            with self.subTest(options=options):
                result = command("analyze", "examples/shortcut.json", *options)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertTrue(result.stderr.strip())
                self.assertNotIn("Traceback", result.stderr)
