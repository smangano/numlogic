"""M14 binary synthesis on small, constructed controls."""

import json
import unittest
from unittest.mock import patch

from oel import driver, rank_search, scanner


HALVE = [[0, 0], [0, 1]] * 3
FLIP_LOW = [[1, 0], [2, 0], [2, 1], [2, 1], [2, 0], [2, 0]]
INCREMENT = [[1, 0], [0, 0], [2, 1], [1, 1], [2, 0], [1, 0]]


class RankSearchTests(unittest.TestCase):
    def test_canonical_order(self):
        for n, expected in enumerate((1, 12, 216), start=1):
            shapes = list(rank_search.shapes(n))
            self.assertEqual(len(shapes), expected)
            self.assertEqual(shapes, sorted(set(shapes)))
            for shape in shapes:
                seen = {0}
                for i, q in enumerate(shape):
                    self.assertIn(i // 2, seen)
                    self.assertLessEqual(q, len(seen))
                    seen.add(q)
                self.assertEqual(seen, set(range(n)))

    def test_first_verified_rank_and_timing(self):
        for rows, period, attempts in [(HALVE, 1, 3), (FLIP_LOW, 2, 7)]:
            packet, stats = rank_search.search(rows)
            self.assertEqual(stats, dict(attempts=attempts, submitted=1, verified=1,
                                         refuted=0, unsupported=0))
            args = packet["candidate"]["args"]
            self.assertEqual(args, dict(rank=[[0, 0], [0, 1]], delay=0, period=period))
            saved = json.loads(json.dumps(packet))
            with patch.object(driver, "produce", side_effect=AssertionError):
                self.assertEqual(driver.check(saved["candidate"], saved)["verdict"], "verified")

    def test_sample_cannot_certify(self):
        # Even a useless prefilter leaves both false ranks to the product checker.
        with patch.object(scanner, "orbit", side_effect=lambda rows, x, t: [x] * (t+1)):
            packet, stats = rank_search.search(HALVE)
        self.assertEqual((stats["submitted"], stats["refuted"]), (3, 2))
        self.assertEqual(driver.check(packet["candidate"], packet)["verdict"], "verified")

    def test_continue_after_unsupported_one_state(self):
        produce = driver.produce

        def restricted(claim):
            if len(claim["args"]["rank"]) == 2:
                return dict(format=driver.PACKET, candidate=claim,
                            kind="unsupported", body="test limit")
            return produce(claim)

        with patch.object(driver, "produce", side_effect=restricted):
            packet, stats = rank_search.search(HALVE)
        self.assertEqual(len(packet["candidate"]["args"]["rank"]), 4)
        self.assertGreater(stats["unsupported"], 0)
        self.assertEqual(stats["submitted"], stats["unsupported"] + 1)
        self.assertEqual(stats["refuted"], 0)

    def test_exhaustion_on_increment(self):
        # Zero never returns and its binary rank is always zero.
        self.assertEqual(scanner.orbit(INCREMENT, 0, 4), [0, 1, 2, 3, 4])
        packet, stats = rank_search.search(INCREMENT)
        self.assertIsNone(packet)
        self.assertEqual(stats, dict(attempts=140200, submitted=0, verified=0,
                                     refuted=0, unsupported=0))

    def test_bad_input_or_invalid_evidence_stops(self):
        with self.assertRaises(ValueError):
            rank_search.search([[0, 0]])
        with patch.object(driver, "produce", return_value={}):
            with self.assertRaisesRegex(RuntimeError, "invalid"):
                rank_search.search(HALVE)
