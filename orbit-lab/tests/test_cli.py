"""Exercise the public trace command from the Orbit Lab directory."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parents[1]


def trace_command(path, seed, steps):
    return subprocess.run(
        [sys.executable, "-B", "-m", "orbitlab", "trace", str(path),
         "--seed", str(seed), "--steps", str(steps)],
        cwd=ROOT, capture_output=True, encoding="utf-8", timeout=10,
    )


class TraceCommandTests(unittest.TestCase):
    def trace(self, path, seed, steps):
        result = trace_command(path, seed, steps)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        return json.loads(result.stdout)

    def assert_rejected(self, path, seed=8, steps=1):
        result = trace_command(path, seed, steps)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertTrue(result.stderr.strip())
        self.assertNotIn("Traceback", result.stderr)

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
            rule = {"format": "orbit-lab.rule.v1", "name": "Double", "expr": ["shl", "x", 1]}
            path.write_text(json.dumps(rule), encoding="utf-8")
            data = self.trace(path, 2**100, 1)
            self.assertEqual(data["states"], [str(2**100), str(2**101)])

    def test_invalid_arguments(self):
        for seed, steps in [(-1, 1), (1, -1), ("1.5", 0), (0, "two")]:
            with self.subTest(seed=seed, steps=steps):
                self.assert_rejected("examples/shortcut.json", seed, steps)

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
