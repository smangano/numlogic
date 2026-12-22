"""M14 certificates must replay from the published bytes without any search."""
import copy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rediscover as run
from oel import driver, price_search, priced, rank_search, scanner


EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


class RediscoveryTests(unittest.TestCase):
    def test_replay_without_candidates_or_solver(self):
        with patch.object(rank_search, "search", side_effect=AssertionError), \
                patch.object(price_search, "search", side_effect=AssertionError), \
                patch.object(priced, "produce", side_effect=AssertionError), \
                patch.object(driver, "produce", side_effect=AssertionError):
            run.verify(EXAMPLES)

    def test_packet_binding(self):
        for code in run.machines():
            packet = run.read(EXAMPLES / f"m14/{code}.json")
            with self.assertRaises(ValueError):
                run.check(run.decode(1), packet)
            damaged = copy.deepcopy(packet)
            damaged["candidate"]["rows"][0][1] = not damaged["candidate"]["rows"][0][1]
            with self.assertRaises(ValueError):
                run.check(run.decode(code), damaged)
            with self.assertRaises(ValueError):
                run.check(run.decode(code), dict(packet, format="old"))
            with self.assertRaises(ValueError):
                run.check(run.decode(code), dict(packet, kind="unsupported"))

    def test_summary_binding(self):
        record = run.read(EXAMPLES / run.SUMMARY)["results"][0]
        for k, v in [("sha256", "0"*64), ("file", "../packet"), ("method", "bad"),
                     ("states", False), ("gap", 0), ("attempts", -1), ("nodes", 0)]:
            with self.subTest(k=k), self.assertRaises(ValueError):
                run.inspect(EXAMPLES, record["machine"], dict(record, **{k: v}))
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)
            summary = run.read(EXAMPLES / run.SUMMARY)
            summary["results"].pop()
            run.save(path / run.SUMMARY, summary)
            with self.assertRaises(ValueError):
                run.verify(path)

    def test_proposal_scaling(self):
        args = price_search._proposal((0, 0), 1, [1.0, 1.5, 0.5])
        self.assertEqual(args, dict(next=[0, 0], pay=[2, 3], end=[1], gap=1))
        self.assertIsNone(price_search._fit((0, 0), [(1, 3)], {"dominated": 0}))

    def test_price_search_original_toy_scanner(self):
        # tick(x) = x. The first shape admits constant bit costs.
        rows = [[0, 0], [1, 0], [0, 1], [1, 1], [0, 0], [0, 0]]
        self.assertEqual(scanner.tick(scanner.table(rows), 12), 12)
        packet, counts = price_search.search(rows)
        self.assertEqual(run.check(rows, packet)["method"], "priced")
        self.assertEqual(counts["attempts"], 1)
        self.assertEqual(counts["fallback_lp"], 0)

    def test_bad_sample_fit_cannot_be_a_proof(self):
        # With a one-state reader a zero bit costing more than a one
        # does not help if this scanner increases width from zero.
        rows = [[1, 0], [1, 1], [2, 1], [2, 0], [2, 0], [2, 0]]
        self.assertEqual(scanner.tick(scanner.table(rows), 0), 1)
        with patch.object(price_search, "shapes", side_effect=lambda n: [(0, 0)] if n == 1 else []), \
                patch.object(price_search, "_fit", return_value=[1, 1, 0]), \
                patch.object(price_search, "_all_length", return_value=None):
            packet, counts = price_search.search(rows)
        self.assertIsNone(packet)
        self.assertEqual(counts["unsupported"], 2)
        self.assertEqual(counts["fallback_no_fit"], 2)
