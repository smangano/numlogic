"""Search regression tests use only small control scanners."""

from itertools import product
from pathlib import Path
import sys
import unittest

from oel.grouping_graph import admits
from oel.grouping_product import certify
from oel.grouping_reader import normalize
from oel.grouping_search import DIRECT, FLAT, PAIRED, observation, run, signature
from oel.grouping_validation import CONTROLS, INCREMENT

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments/groupings-1494"))
from compare import check_record, shortest
from pilot import export


class SearchTests(unittest.TestCase):
    def test_observation(self):
        for code, obs in CONTROLS.items():
            self.assertEqual(normalize(obs, FLAT), normalize(observation(code), FLAT))

    def test_schedules(self):
        samples = {}
        for arm in DIRECT + PAIRED:
            result = run(INCREMENT, arm, 0, attempts=32)
            log = result["attempts"]
            self.assertEqual(log[0]["kind"], "base")
            self.assertLessEqual(len(log), 32)
            self.assertIn(result["stop"], ("attempts", "exhausted", "uniform-memory"))
            if arm in PAIRED:
                self.assertEqual(len(log), 32)
                samples[arm] = {r["attempt"]: r["draw"] for r in log if r["kind"] == "fresh"}
            for row in result["archive"]:
                check_record(INCREMENT, row)
        self.assertEqual(samples["neutral"], samples["evolution"])
        self.assertEqual(sorted(samples["neutral"]), [*range(2, 17), 24, 32])
        for i in range(2, 17):
            self.assertEqual(samples["neutral"][i], samples["random"][i])

    def test_cut_limit(self):
        first = run(INCREMENT, "directed", 0, attempts=1)["archive"][0]
        joint, _, _, _, cuts = check_record(INCREMENT, first)
        with self.assertRaises(OverflowError):
            certify(INCREMENT, joint, first["witnesses"], limit=len(cuts)-1)

    def test_signatures(self):
        moves = (1, 0, -2)
        edges = ((0, 1), (1, 0), (1, 2), (2, 0), (2, 2))
        words = [w for n in range(1, 9) for w in product((1, -2), repeat=n)]
        yes = {w for w in words if admits(moves, edges, w)}
        count, missing = signature(moves, edges)
        self.assertEqual(count, len(yes))
        for i, w in enumerate(words[:62], 2):
            self.assertEqual(bool(missing & (1 << i)), w not in yes)

    def test_entire_intersection(self):
        both = (1, -2), ((0, 0), (0, 1), (1, 0), (1, 1))
        alternating = (1, -2), ((0, 1), (1, 0))
        shrink = (-2,), ((0, 0),)
        self.assertEqual(shortest(alternating, [both])["word"], (1, 1))
        self.assertEqual(shortest(alternating, [both, shrink])["word"], (-2, -2))
        self.assertEqual(shortest(both, [alternating])["status"], "absent")
        self.assertEqual(shortest(alternating, [both], 1)["status"], "unresolved")

    def test_export_no_examples(self):
        modules = dict(export())
        self.assertNotIn("example_reader", modules["oel.coverage"])
        self.assertNotIn("oel.grouping_validation", modules)
        self.assertNotIn("oel.coverage_lean", modules)
        self.assertNotIn("oel.grouping_replay", modules)
