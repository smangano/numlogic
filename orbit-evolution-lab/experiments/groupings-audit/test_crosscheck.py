"""Synthetic tests only. Run with python3 -B -m unittest -v."""
import unittest
from itertools import product

from crosscheck import possible, starts


class CrosscheckTest(unittest.TestCase):
    def test_width_boundaries(self):
        # Two finite-length positive classes and a repeating positive class.
        # The unreachable self-loop on 5 feeds 1 but cannot make 1 unbounded.
        step = [(1, 2), (3, 4), (3, 4), (3, 6), (3, 6), (5, 1), (3, 6)]
        label = [0, None, 1, None, 2, None, 3]
        for floor, expected in [(0, {0, 1, 2, 3}), (1, {1, 2, 3}),
                                (2, {2, 3}), (3, {3}), (10**100, {3})]:
            self.assertEqual(starts(step, label, floor), expected)

    def test_cycles_feed_acyclic_states(self):
        step = [(1, 2), (1, 2), (3, 4), (3, 5), (3, 5), (3, 5)]
        self.assertEqual(starts(step, [0, None, 1, None, 2, 3], 10**50), {1, 2, 3})

    def test_against_canonical_words(self):
        # Exhaust every binary transition function on a two-state core.
        # Split states by ending bit, plus a dedicated empty-word root.
        for a, b, c, d in product(range(2), repeat=4):
            first = (1 + 2*a, 2 + 2*b)
            other = (1 + 2*c, 2 + 2*d)
            step = [first, first, first, other, other]
            label = [0, None, 1, None, 2]
            for floor in range(5):
                expected = {0} if floor == 0 else set()
                # At length >= max(1, floor) + n the first n transitions
                # repeat a state. Removing that cycle keeps the final 1
                # and leaves at least max(1, floor) bits. Therefore this
                # finite range suffices to witness every possible label.
                for width in range(max(1, floor), max(1, floor) + len(step)):
                    for bits in product((0, 1), repeat=width-1):
                        q = 0
                        for bit in bits + (1,):
                            q = step[q][bit]
                        expected.add(label[q])
                self.assertEqual(starts(step, label, floor), expected)

    def test_against_explicit_walks(self):
        # All directed graphs on two vertices, including sinks and self-loops.
        alphabet = {1: "G", -2: "S", 0: "Z"}
        pairs = list(product(range(2), repeat=2))
        for mask in range(16):
            edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
            for moves in product(alphabet, repeat=2):
                for length in range(4):
                    expected = {}
                    for path in product(range(2), repeat=length+1):
                        if all(e in edges for e in zip(path, path[1:])):
                            w = "".join(alphabet[moves[q]] for q in path[:-1])
                            expected.setdefault(w, set()).add(path[0])
                    for chars in product("GSZ", repeat=length):
                        w = "".join(chars)
                        self.assertEqual(possible(moves, edges, w), expected.get(w, set()))

    def test_start_only(self):
        allowed = starts([(1, 2), (1, 2), (1, 3), (1, 3)], [0, None, 1, 1], 1)
        viable = possible([0, 1], [(1, 0), (0, 0)], "GZ")
        self.assertEqual(allowed, {1})
        self.assertEqual(allowed & viable, {1})

    def test_errors(self):
        with self.assertRaises(ValueError):
            starts([(0, 0)], [None], 1)
        with self.assertRaises(ValueError):
            starts([(0, -1)], [0], 2)
        with self.assertRaises(ValueError):
            starts([(0, 0)], [0], -1)
        with self.assertRaises(ValueError):
            possible([1], [(0, 1)], "G")
        with self.assertRaises(ValueError):
            possible([1], [], "xG")


if __name__ == "__main__":
    unittest.main()
