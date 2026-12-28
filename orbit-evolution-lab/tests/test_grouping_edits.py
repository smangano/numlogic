"""Generation and lineage on small arithmetic controls and synthetic readers."""

import unittest
from random import Random

from oel.grouping_edits import EDITS, distinction, edit, fresh, uniform
from oel.grouping_product import product
from oel.grouping_reader import Moore, bounded_normalize, normalize
from oel.grouping_validation import CONTROLS, FLAT, HALVE, reference


LENGTH = Moore(0, ((1, 1), (2, 2), (0, 0)), (0, 1, 1))
ONES = Moore(0, ((0, 1), (1, 0)), (0, 1))


class GroupingEditTests(unittest.TestCase):
    def setUp(self):
        self.obs = CONTROLS[HALVE]
        self.left = product(HALVE, normalize(self.obs, LENGTH))
        self.right = product(HALVE, normalize(self.obs, ONES))

    def assert_partition(self, joint, key):
        forward, reverse = {}, {}
        for x in [*range(512), 1 << 100, 2**150 - 1]:
            expected, actual = key(x), joint.vertex(x)
            self.assertEqual(forward.setdefault(expected, actual), actual)
            self.assertEqual(reverse.setdefault(actual, expected), expected)

    def test_fresh_draw_order(self):
        self.assertEqual(fresh(Random(73)),
                         Moore(0, ((0, 3), (1, 3), (2, 0), (3, 3)), (0, 1, 0, 0)))
        stream = Random(73)
        self.assertEqual({len(fresh(stream).step) for _ in range(64)}, {1, 2, 4, 8, 16})
        with self.assertRaises(OverflowError):
            fresh(Random(73), limit=3)

    def test_redirect_reaches_spare_label_and_reattaches_move(self):
        raw, args = edit("redirect", Random(5), self.left)
        self.assertEqual(args, (4, 1, 5))
        self.assertIsNone(self.left.joint.label[5])
        self.assertEqual(raw.label[5], -1)
        self.assertEqual(raw.step[4], (5, 5))
        child = normalize(self.obs, raw)
        self.assertNotEqual(child.vertex(4), child.vertex(6))
        self.assertEqual(child.moves[child.vertex(6)], -1)
        # Redirect to the old zero class. The move still comes from x.
        raw, args = edit("redirect", Random(4), self.left)
        self.assertEqual(args, (1, 1, 0))
        child = normalize(self.obs, raw)
        self.assertEqual(child.moves[child.vertex(2)], -1)
        self.assertNotEqual(child.vertex(2), child.vertex(0))

    def test_clone_copies_normalized_state_and_changes_two_arcs(self):
        old = self.left.joint
        raw, args = edit("clone", Random(5), self.left)
        self.assertEqual(args, (5, 4, 0, 1, 7))
        expected = list(old.step)
        expected.append((old.step[5][0], 7))
        expected[4] = (7, old.step[4][1])
        self.assertEqual(raw.step, tuple(expected))
        self.assertEqual(raw.label[7], raw.label[5])
        self.assertEqual(old, normalize(self.obs, LENGTH))

    def test_relabel_no_retries(self):
        raw, args = edit("relabel", Random(1), self.left)
        self.assertEqual(args, ("split", 2))
        self.assertEqual(len(normalize(self.obs, raw).moves), 4)
        raw, args = edit("relabel", Random(0), self.left)
        self.assertEqual(args, ("merge", 1, 2))
        self.assertEqual(normalize(self.obs, raw), normalize(self.obs, FLAT))
        base = product(HALVE, normalize(self.obs, FLAT))
        self.assertEqual(edit("relabel", Random(0), base), (None, ("merge",)))
        self.assertEqual(edit("relabel", Random(1), base), (None, ("split",)))

    def test_preimage_and_join(self):
        a, b = self.left.joint.vertex, self.right.joint.vertex
        raw, edge = edit("preimage", Random(0), self.left)
        self.assertEqual(edge, (1, 1))
        self.assert_partition(normalize(self.obs, raw),
                              lambda x: (a(x), (a(x), a(x // 2)) == edge))
        # A synthetic one-class product has no eligible successor split.
        one = product(HALVE, normalize(FLAT, FLAT))
        self.assertEqual(edit("preimage", Random(0), one), (None, ()))
        raw, args = edit("join", Random(0), self.left, self.right)
        self.assertEqual(args, ())
        self.assert_partition(normalize(self.obs, raw), lambda x: (a(x), b(x)))
        with self.assertRaises(ValueError):
            edit("join", Random(0), self.left)

    def test_uniform_future_matches_concrete_move_prefixes(self):
        for code, obs in CONTROLS.items():
            joint = normalize(obs, FLAT)
            for depth in range(2, 5):
                joint = normalize(obs, uniform(product(code, joint)))

                def prefix(x):
                    moves = []
                    for _ in range(depth):
                        y = reference(code, x)
                        moves.append(y.bit_length() - x.bit_length())
                        x = y
                    return tuple(moves)

                self.assert_partition(joint, prefix)

    def test_lineage_both_directions_and_duplicates(self):
        for kind in EDITS:
            raw, _ = edit(kind, Random(0), self.left, self.right)
            parent, child = self.left.joint, normalize(self.obs, raw)
            for a, b in ((parent, child), (child, parent)):
                x, y = distinction(a, b)
                self.assertNotEqual(a.vertex(x) == a.vertex(y), b.vertex(x) == b.vertex(y))
        raw, _ = edit("join", Random(0), self.left, self.left)
        self.assertIsNone(distinction(self.left.joint, normalize(self.obs, raw)))

    def test_intermediate_peaks_and_exact_limits(self):
        # All reachable rows collapse to the constant partition.
        redundant = Moore(0, LENGTH.step, (0, 0, 0))
        joint, peak = bounded_normalize(FLAT, redundant, limit=6)
        self.assertEqual((joint.states, peak), (2, 6))
        with self.assertRaises(OverflowError):
            bounded_normalize(FLAT, redundant, limit=5)
        with self.assertRaises(OverflowError):
            normalize(FLAT, Moore(0, ((0, 0),) * 7, (0,) * 7), limit=6)
        a, b = self.left.joint, self.right.joint
        witness, peak = distinction(a, b, with_peak=True)
        self.assertIsNotNone(witness)
        raw, _ = edit("join", Random(0), self.left, self.right, limit=peak)
        self.assertEqual(peak, len(raw.step))
        with self.assertRaises(OverflowError):
            distinction(a, b, limit=peak - 1)
        with self.assertRaises(OverflowError):
            edit("join", Random(0), self.left, self.right, limit=peak - 1)
        with self.assertRaises(OverflowError):
            edit("clone", Random(0), self.left, limit=a.states)
        with self.assertRaises(OverflowError):
            uniform(self.left, limit=len(self.left.step) - 1)
        with self.assertRaises(OverflowError):
            edit("preimage", Random(0), self.left, limit=len(self.left.step) - 1)
