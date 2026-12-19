"""Exercise the public trace command from the Orbit Lab directory."""

import io
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orbitlab.__main__ import main


ROOT = Path(__file__).resolve().parents[1]


def trace_command(path, seed, steps, *options):
    return subprocess.run(
        [sys.executable, "-B", "-m", "orbitlab", "trace", str(path),
         "--seed", str(seed), "--steps", str(steps), *options],
        cwd=ROOT, capture_output=True, encoding="utf-8", timeout=10,
    )


class TraceCommandTests(unittest.TestCase):
    def trace(self, path, seed, steps):
        result = trace_command(path, seed, steps)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        return json.loads(result.stdout)

    def assert_rejected(self, path, seed=8, steps=1, *options):
        result = trace_command(path, seed, steps, *options)
        self.assertEqual(result.returncode, 2)
        self.assertEqual(result.stdout, "")
        self.assertTrue(result.stderr.strip())
        self.assertNotIn("Traceback", result.stderr)
        return result.stderr

    def test_examples(self):
        for filename, name, expected in [
            ("3729-a", "Pair 3729 A", [504, 1008, 2016, 4032]),
            ("3729-b", "Pair 3729 B", [504, 0, 0, 0]),
            ("shortcut", "Shortcut Collatz", [3, 5, 8, 4, 2, 1, 2, 1]),
            ("shortcut", "Shortcut Collatz", [8]),
        ]:
            with self.subTest(rule=filename, seed=expected[0]):
                data = self.trace(f"examples/{filename}.json", expected[0], len(expected) - 1)
                self.assertEqual(data, {
                    "format": "orbit-lab.trace.v1", "rule": name,
                    "states": [str(x) for x in expected],
                })

    def test_wolfram_fixture(self):
        fixture = ROOT / "wolfram" / "3729-a.trace.json"
        self.assertEqual(self.trace("examples/3729-a.json", 504, 96),
                         json.loads(fixture.read_text(encoding="utf-8")))

    def test_exact_decimal_beyond_default_python_digit_limit(self):
        seed = "2" + "0" * 5000
        data = self.trace("examples/shortcut.json", seed, 1)
        self.assertEqual(data["states"], [seed, "1" + "0" * 5000])

    def test_wide_integer_and_path_with_spaces(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "left shift.json"
            rule = {"format": "orbit-lab.rule.v1", "name": 'Double "x"\n× 2', "expr": ["shl", "x", 1]}
            path.write_text(json.dumps(rule), encoding="utf-8")
            data = self.trace(path, 2**100, 1)
            self.assertEqual(data["rule"], rule["name"])
            self.assertEqual(data["states"], [str(2**100), str(2**101)])

    def test_invalid_arguments(self):
        for seed, steps in [(-1, 1), (1, -1), ("1.5", 0), (0, "two")]:
            with self.subTest(seed=seed, steps=steps):
                self.assert_rejected("examples/shortcut.json", seed, steps)

    def test_max_bits_is_inclusive_and_never_emits_a_partial_trace(self):
        path = "examples/3729-a.json"
        result = trace_command(path, 504, 3, "--max-bits", "12")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["states"], ["504", "1008", "2016", "4032"])
        self.assertIn("tick 3", self.assert_rejected(path, 504, 3, "--max-bits", "11"))
        self.assertIn("tick 0", self.assert_rejected(path, 504, 0, "--max-bits", "8"))
        self.assert_rejected(path, 0, 0, "--max-bits", "0")

    def test_oversized_shift_is_rejected_even_for_zero_and_no_steps(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "shift.json"
            rule = {"format": "orbit-lab.rule.v1", "name": "Huge", "expr": ["shl", "x", 10**11]}
            path.write_text(json.dumps(rule), encoding="utf-8")
            self.assertIn("shift amount", self.assert_rejected(path, 0, 0))

    def test_memory_error_is_diagnostic(self):
        argv = ["orbitlab", "trace", "unused.json", "--seed", "1", "--steps", "1"]
        with patch.object(sys, "argv", argv), patch.object(Path, "read_text", side_effect=MemoryError), \
                patch.object(sys, "stderr", new_callable=io.StringIO) as errors:
            with self.assertRaises(SystemExit) as exit_status:
                main()
        self.assertEqual(exit_status.exception.code, 2)
        self.assertIn("out of memory", errors.getvalue())

    def test_closed_pipe_exits_quietly(self):
        read_end, write_end = os.pipe()
        os.close(read_end)
        with os.fdopen(write_end, "wb") as writer:
            result = subprocess.run(
                [sys.executable, "-B", "-m", "orbitlab", "trace", "examples/shortcut.json",
                 "--seed", "27", "--steps", "200000"],
                cwd=ROOT, stdout=writer, stderr=subprocess.PIPE, timeout=10,
            )
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr, b"")

    def test_invalid_files_and_expressions(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "rule.json"
            self.assert_rejected(path)
            path.write_text("{", encoding="utf-8")
            self.assert_rejected(path)
            marker = Path(directory) / "unexpected"
            for expr in [
                ["unknown", "x", 1], ["add", 1], ["shr", "x", -1],
                ["parity", ["shl", 1, "x"], 0],  # Unused branch for even seed.
                f"__import__('pathlib').Path({str(marker)!r}).touch()",
            ]:
                with self.subTest(expr=expr):
                    rule = {"format": "orbit-lab.rule.v1", "name": "Bad", "expr": expr}
                    path.write_text(json.dumps(rule), encoding="utf-8")
                    self.assert_rejected(path)
                    self.assertFalse(marker.exists())
