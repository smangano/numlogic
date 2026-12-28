"""Unrelated arithmetic controls only."""

import unittest

from direct import Construction, agreement, product, suffixes
from oel.grouping_search import FLAT
from oel.grouping_validation import INCREMENT


class TargetedControl(unittest.TestCase):
    def test_reference_and_split(self):
        # The only two consecutive gains under x -> x+1 start at x=0.
        # A graph recording only the next gain still admits arbitrarily many.
        target = (1,)*6
        search = Construction(INCREMENT, target)
        base = search.offer(FLAT, "move")
        self.assertTrue(base.paths)
        ref = search.backward(base)
        self.assertFalse(ref.paths)
        self.assertEqual(agreement(base, ref)[0], 1)
        self.assertEqual(agreement(ref, ref)[0], 5)
        for x in range(256):
            i = ref.graph.joint.vertex(x)
            for length in range(1, 6):
                self.assertEqual(i in ref.layers[-length-1],
                                 all((x+t+1).bit_length() > (x+t).bit_length()
                                     for t in range(length)))
        wins = search.beam(base, ref)
        self.assertTrue(wins)
        for hit in wins:
            j = search.coarsen(hit).graph.joint
            self.assertEqual(suffixes(product(INCREMENT, j), target)[1], 0)

    def test_reproducible(self):
        def solve():
            return Construction(INCREMENT, (1,)*6).run()
        first = solve()
        self.assertEqual(first, solve())
        self.assertEqual(first["attempts"], len(first["log"]))
        self.assertEqual(first["best"]["lineage"][0], 1)

    def test_actual_path(self):
        with self.assertRaisesRegex(ValueError, "target is realizable"):
            Construction(INCREMENT, (1, 1)).run()


if __name__ == "__main__":
    unittest.main()
