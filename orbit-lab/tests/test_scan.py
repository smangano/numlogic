"""Independent checks of the M10 scanner, generated circuits and observation limits."""

from itertools import combinations
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

from orbitlab import scan


ROOT = Path(__file__).resolve().parents[2]
SHOW = runpy.run_path(str(ROOT / "claude/machines/show.py"))
CONTROLS = (26, 315, 321, 1710, 2457, 2574, 17169, 29127)


def reference(code, width):
    table = SHOW["dec"](code, 3)
    return [SHOW["step"](table, 3, x) for x in range(1 << width)]


class ScannerTests(unittest.TestCase):
    def test_census_and_family_match_previous_convention(self):
        codes = list(scan.canonical_codes())
        self.assertEqual(len(codes), 4176)
        self.assertEqual(codes, sorted(set(codes)))
        # Keep the audit's path insertion and unqualified imports local.
        with patch.object(sys, "path", sys.path.copy()), patch.dict(sys.modules):
            audit = runpy.run_path(str(ROOT / "experiments/SmallMachineWidthAudit.py"))
        for code in codes:
            key = "".join(str(2*q + b) for q, b in audit["family"](code))
            self.assertEqual(scan.family(code), key)
        self.assertEqual(scan.family(315), "031422")
        self.assertEqual(scan.family(321), "031522")
        self.assertEqual(scan.family(321), scan.family(19278))

    def test_circuits_and_exact_integer_steps_through_eight_bits(self):
        for code in CONTROLS:
            table = SHOW["dec"](code, 3)
            self.assertEqual(scan.transitions(code), [list(pair) for pair in table.values()])
            expected = reference(code, 8)
            self.assertEqual([scan.step(code, x) for x in range(256)], expected)
            for n in range(1, 9):
                actual = [scan.circuit_output(code, n, x) for x in range(1 << n)]
                self.assertEqual(actual, expected[:1 << n], (code, n))
                self.assertLess(max(actual), 1 << (n+1))
        self.assertEqual(scan.step(315, 21), 32)
        self.assertEqual(scan.step(321, 21), 42)
        self.assertEqual(scan.trace(29127, 0, 3), [0, 1, 3, 6])
        self.assertEqual(scan.trace(315, 0, 4), [0] * 5)
        x = (1 << 600) + 21
        self.assertEqual(scan.step(321, x), SHOW["step"](SHOW["dec"](321, 3), 3, x))

    def test_reject_invalid_codes_widths_and_budgets(self):
        for code in (True, 1.0, -1, 6**6, 1):
            with self.assertRaises(ValueError):
                scan.step(code, 0)
        for width, x in ((0, 0), (-1, 0), (8, 256), (3, -1), (3, True)):
            with self.assertRaises(ValueError):
                scan.circuit_output(315, width, x)
        with self.assertRaises(ValueError):
            scan.trace(315, 0, -1)
        with self.assertRaises(ValueError):
            scan.features(315, "GB")
        with self.assertRaises(ValueError):
            scan.features(0, "B")  # Unreachable states.


class ViewTests(unittest.TestCase):
    def test_generator_flip_rates_against_independent_integer_steps(self):
        for code in CONTROLS:
            values = reference(code, 8)
            g = scan.features(code, "G")
            for n in range(3, 8):
                half = 1 << n
                changes = [values[x] ^ values[x+half] for x in range(half)]
                for bit, name in enumerate(("first_flush", "old_top", "new_top"), n-1):
                    flips = sum((diff >> bit) & 1 for diff in changes)
                    self.assertEqual(g[f"n{n}_{name}_flips"], flips / half)
        self.assertNotEqual(scan.features(315, "G"), scan.features(321, "G"))

    def test_boolean_sensitivity_dependencies_and_live_gates(self):
        for code in CONTROLS:
            values = reference(code, 8)
            b = scan.features(code, "B")
            supports = []
            for i in range(9):
                ones = sum((v >> i) & 1 for v in values)
                self.assertEqual(b[f"ones_{i}"], ones / 256)
                flips = [sum(((v ^ values[x ^ (1 << j)]) >> i) & 1
                             for x, v in enumerate(values)) for j in range(8)]
                self.assertEqual(b[f"sensitivity_{i}"], sum(flips) / 256)
                supports.append({j for j, n in enumerate(flips) if n})
            self.assertEqual(b["dependencies"], sum(map(len, supports)))
            self.assertEqual(b["shared"], sum(len(u & v) for u, v in combinations(supports, 2)))
            with patch.object(scan._Circuit, "evaluate", side_effect=AssertionError):
                self.assertEqual(scan.count_features(code),
                                 {k: v for k, v in b.items() if k.startswith("count_")})
        # Every emission of table 26 is zero. All state gates are dead.
        self.assertEqual(set(scan.features(26, "B").values()), {0})

    def test_orbit_metrics_after_a_repeat_and_with_censoring(self):
        zero = scan.features(26, "O")
        self.assertEqual(zero["repeated"], 1)
        self.assertEqual(zero["shrink"], 31 / 512)
        self.assertEqual(zero["max_zero_run"], 4)
        for code in (315, 29127):
            o = scan.features(code, "O")
            histories = [scan.trace(code, seed, 16) for seed in range(32)]
            censored = sum(len(set(row)) == 17 for row in histories)
            grew = sum(b.bit_length() > a.bit_length()
                       for row in histories for a, b in zip(row, row[1:]))
            self.assertEqual(o["censored"], censored / 32)
            self.assertEqual(o["growth"], grew / 512)
        self.assertGreater(scan.features(315, "O")["peak_bits"], 8)
        self.assertGreater(scan.features(29127, "O")["censored"], 0)

    def test_state_renaming_view_isolation_and_call_order(self):
        # Interchange states 1 and 2 while retaining start 0.
        table = SHOW["dec"](315, 3)
        order = (0, 2, 1)
        renamed = sum((2*order[q] + out) * 6**(2*order[s] + bit)
                      for (s, bit), (q, out) in table.items())
        features = {v: scan.features(315, v) for v in "GBOR"}
        self.assertEqual(features, {v: scan.features(renamed, v) for v in "ROBG"})
        self.assertEqual(len(features["R"]), 12)
        with patch.object(scan, "_Circuit", side_effect=AssertionError):
            self.assertEqual(scan.features(315, "O"), features["O"])
        with patch.object(scan, "_history", side_effect=AssertionError):
            for view in "GBR":
                self.assertEqual(scan.features(315, view), features[view])


if __name__ == "__main__":
    unittest.main()
