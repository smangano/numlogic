"""Reference-free beam controls on the unrelated increment scanner."""

import unittest
from unittest.mock import patch

import beam
from oel.grouping_graph import admits
from oel.grouping_validation import INCREMENT


class BeamTests(unittest.TestCase):
    def test_increment(self):
        # Only x = 0 starts with two consecutive gains. No x has three.
        word = (1,) * 6
        with patch("direct.agreement", side_effect=AssertionError), \
             patch.object(beam.Construction, "backward", side_effect=AssertionError):
            log, winners = beam.solve(INCREMENT, word)
        self.assertTrue(winners)
        self.assertGreater(log[0]["paths"], 0)
        self.assertEqual(winners, sorted(winners, key=beam.rank))
        self.assertTrue(all("exact" not in row for row in log))
        for hit in winners:
            self.assertEqual(log[hit.attempt - 1]["status"], "admitted")
            self.assertFalse(admits(hit.graph.joint.moves, hit.graph.edges, word))
        self.assertEqual((log, winners), beam.solve(INCREMENT, word))

    def test_base_and_cap(self):
        log, winners = beam.solve(INCREMENT, (-2,))
        self.assertEqual((len(log), winners[0].attempt), (1, 1))
        with patch.object(beam, "BEAM_END", 1):
            log, winners = beam.solve(INCREMENT, (1,) * 6)
        self.assertEqual((len(log), winners), (1, []))

    def test_realizable(self):
        with patch.object(beam, "ROUNDS", 2):
            _, winners = beam.solve(INCREMENT, (1, 1))
        self.assertFalse(winners)


if __name__ == "__main__":
    unittest.main()
