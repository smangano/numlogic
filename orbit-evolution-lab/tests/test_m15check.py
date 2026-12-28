"""M15 finite products against independent concrete semantics."""
import unittest

from oel import m15check as check
from oel.scanner import tick


ROWS = ((1, 0), (2, 0), (2, 1), (1, 1), (2, 0), (0, 1))
Q = (0, 1, 0, 1, 1, 1)
BLOCKS = {"V": (2, (23, 9, 21, 26, 29, 11)), "W": (3, (15, 21, 27, 29, 11, 23))}
POSITION = (1, 2, 1, 0)


def defect(i, u):
    # A zero is charged iff its distance from the previous zero is odd.
    last = -2 + i % 2
    cost = 0
    for j in range(u.bit_length()):
        if not u & (1 << j):
            cost += (j - last) % 2
            last = j
    return cost


def read(reader, i, u):
    a, m, r, beta = reader
    for j in range(u.bit_length() + m):
        if (a*i + j) % m == r and (u >> j) & 1 == beta:
            return j
    return None


class M15Checks(unittest.TestCase):
    def test_tight_graph_recognizes_equal_cost_exactly_on_small_inputs(self):
        self.assertTrue(check.check_tick()["ok"])
        _, roots, tight = check._product()
        for i in range(6):
            for u in range(64):
                after = tick(ROWS, u ^ Q[i])
                delta = defect((i + 1) % 6, after) - defect(i, u)
                self.assertLessEqual(delta, 0)
                nodes = set(roots[i])
                for j in range(u.bit_length() + 3):
                    nodes = {end for node in nodes for x, _, end in tight[node]
                             if x == ((u >> j) & 1)}
                self.assertEqual(check._ACCEPT in nodes, delta == 0, (i, u))
                if delta == 0:
                    difference = read(POSITION, (i + 1) % 6, after) - read(POSITION, i, u)
                    self.assertEqual(abs(difference), 1)

    def test_removals_with_empty_and_nonempty_suffixes(self):
        for name, (shift, digits) in BLOCKS.items():
            result = check.check_removal(name)
            self.assertTrue(result["ok"])
            self.assertEqual(result["delta"], -1 if name == "V" else 0)
            for i, digit in enumerate(digits):
                for u in (0, 1, 5, 8, 511, 1 << 90):
                    expected = defect(i + shift, u) - defect(i, digit + 32*u)
                    self.assertEqual(expected, result["delta"])

    def test_gain_and_failures(self):
        self.assertTrue(check.check_gain(POSITION, "W", 5)["ok"])
        self.assertTrue(check.check_gain([0, 5, 0, 0], "W")["ok"])
        for reader, name, k in [(POSITION, "V", 1), (POSITION, "W", 6),
                                ((1, 10, 1, 0), "W", 1)]:
            result = check.check_gain(reader, name, k)
            self.assertFalse(result["ok"])
            i, u = result["witness"]
            shift, digits = BLOCKS[name]
            j = (i - shift) % 6
            self.assertLess(read(reader, j, digits[j] + 32*u), k + read(reader, i, u))

    def test_motion_and_witnesses(self):
        self.assertTrue(check.check_motion(POSITION)["ok"])
        for reader in [(0, 5, 0, 0), (1, 10, 1, 0), (1, 2, 0, 0), (0, 2, 1, 0)]:
            result = check.check_motion(reader)
            self.assertFalse(result["ok"])
            i, u = result["witness"]
            j, v = (i + 1) % 6, tick(ROWS, u ^ Q[i])
            self.assertEqual(defect(i, u), defect(j, v))
            self.assertNotEqual(abs(read(reader, j, v) - read(reader, i, u)), 1)

    def test_only_total_readers_within_the_language(self):
        special = (1, 2, 1, 1)
        for result in [check.check_gain(special, "W"), check.check_motion(special)]:
            self.assertFalse(result["ok"])
            self.assertIsNone(read(special, *result["witness"]))
        for bad in [None, [1, 2, 1], (0, 0, 0, 0), (0, 11, 0, 1),
                    (True, 1, 0, 0), (1, 2, 2, 0), (1, 2, 0, 3)]:
            with self.assertRaises(ValueError):
                check.check_motion(bad)
        with self.assertRaises(ValueError):
            check.check_gain(POSITION, "W", 0)
        with self.assertRaises(ValueError):
            check.check_removal("base")
