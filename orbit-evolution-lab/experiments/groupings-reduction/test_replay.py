"""Unrelated increment examples for independent reader history verification."""

from dataclasses import asdict
import unittest

from replay import apply, replay
from oel.grouping_reader import Moore, normalize
from oel.grouping_search import digest, observation
from oel.grouping_validation import INCREMENT


def key(joint):
    return digest(asdict(joint))


class ReplayTest(unittest.TestCase):
    def setUp(self):
        raw = Moore(0, ((1, 2), (2, 1), (2, 1)), (0, 1, 2))
        self.start = normalize(observation(INCREMENT), raw)

    def test_incoming_and_root(self):
        # Raw parent has no arcs entering the root. The second edit restores
        # reachability of the donor before minimization.
        expected = Moore(1, ((1, 2), (0, 3), (1, 4), (1, 3), (1, 4)), (0, -1, 1, 2, 3))
        child = apply(INCREMENT, self.start, [[0, 2, 1], [1, 0, 0]])
        self.assertEqual(child, normalize(observation(INCREMENT), expected))
        expected = Moore(0, ((2, 2), (2, 3), (2, 4), (2, 3), (2, 4)), (0, -1, 1, 2, 3))
        child = apply(INCREMENT, self.start, [[1, 2, 2]])
        self.assertEqual(child, normalize(observation(INCREMENT), expected))

    def test_history(self):
        start = self.start
        greedy, walk = [[0, 2, 1]], [[0, 0, 2]]
        smaller, detour = [apply(INCREMENT, start, ops) for ops in (greedy, walk)]
        rows = [
            dict(parent=key(start), child=key(detour), ops=walk, size=detour.states,
                 kind="walk", restart=True),
            dict(parent=key(start), child=key(smaller), ops=greedy, size=smaller.states,
                 kind="greedy", restart=False),
            dict(parent=key(smaller), child=None, ops=None, size=None, kind="greedy", restart=False),
        ]
        log = dict(rounds=rows, best=key(smaller))
        self.assertEqual(replay(INCREMENT, (-2,), start, log), smaller)
        with self.assertRaisesRegex(ValueError, "target still admitted"):
            replay(INCREMENT, (1,), start, log)
        for field, value in (("size", 0), ("child", ""), ("restart", False), ("kind", "greedy")):
            with self.subTest(field=field), self.assertRaises(ValueError):
                corrupt = [dict(rows[0], **{field: value}), *rows[1:]]
                replay(INCREMENT, (-2,), start, dict(log, rounds=corrupt))


if __name__ == "__main__":
    unittest.main()
