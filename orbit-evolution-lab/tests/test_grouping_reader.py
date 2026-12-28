"""Synthetic Moore readers only. No machine tables or search data are needed."""

import unittest

from oel.grouping_reader import Moore, memory, normalize


FLAT = Moore(0, ((0, 0),), (0,))
LENGTH = Moore(0, ((1, 1), (0, 0)), (0, 1))
ONES = Moore(0, ((0, 1), (1, 0)), (3, -1))


class GroupingReaderTests(unittest.TestCase):
    def test_empty_word_and_invalid_prefixes(self):
        joint = normalize(FLAT, FLAT)
        self.assertEqual(joint.vertex(0), 0)
        self.assertEqual(joint.step, ((1, 0), (1, 0)))
        self.assertEqual(joint.label, (0, None))
        joint = normalize(FLAT, LENGTH)
        # Both 0 and 00 are invalid endings. Appending 1 distinguishes them.
        z = joint.step[joint.root][0]
        zz = joint.step[z][0]
        self.assertIsNone(joint.label[z])
        self.assertIsNone(joint.label[zz])
        self.assertNotEqual(joint.vertex(2), joint.vertex(4))
        self.assertNotEqual(z, zz)
        self.assertEqual(joint.states, 4)

    def test_reachable_duplicates_and_unreachable_states(self):
        redundant = Moore(3, ((2, 2), (3, 3), (1, 1), (0, 0), (4, 4)),
                          (91, 91, 34, 34, 99))
        self.assertEqual(normalize(ONES, redundant), normalize(ONES, LENGTH))
        self.assertEqual(memory(ONES, redundant), (8, 4, 4))
        self.assertEqual(memory(ONES, ONES), (4, 4, 0))

    def test_labels_are_local_to_each_move(self):
        # Same partition, with opposite label permutations in the two moves.
        renamed = Moore(0, tuple((s ^ 1, s ^ 3) for s in range(4)), (9, 2, 2, 9))
        joint = normalize(ONES, renamed)
        self.assertEqual(joint, normalize(ONES, LENGTH))
        for x in range(1024):
            v = joint.vertex(x)
            self.assertEqual(joint.moves[v], (3, -1)[x.bit_count() % 2])
            self.assertEqual(v, ((0, 3), (2, 1))[x.bit_count() % 2][x.bit_length() % 2])

    def test_first_witness_uses_low_first_lexicographic_order(self):
        # A leading sentinel distinguishes words of length three.
        grouping = Moore(1, tuple((2*s % 16, (2*s + 1) % 16) for s in range(16)),
                         tuple(s if s >= 8 else 0 for s in range(16)))
        joint = normalize(FLAT, grouping)
        self.assertEqual([joint.vertex(x) for x in (4, 6, 5, 7)], [1, 2, 3, 4])

    def test_invalid_reader_and_input(self):
        for step in (((1, 0),), ((0,),), ((0, True),)):
            with self.assertRaises(ValueError):
                Moore(0, step, (0,))
        with self.assertRaises(ValueError):
            normalize(FLAT, LENGTH).vertex(-1)
