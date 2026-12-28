"""Replay the feasibility comparison without a solver or a second Lean installation."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

from oel.scanner import orbit

PILOT = Path(__file__).resolve().parents[1] / "experiments" / "priced-readers"
DATA = PILOT / "results"


def price(witness, x):
    total = state = 0
    while x:
        k = 2*state + (x & 1)
        total += witness["sol"][k]
        state = witness["dfa"][k]
        x >>= 1
    return total + witness["sol"][2*witness["n"]+state]


class ReaderPilot(unittest.TestCase):
    def test_saved_policies(self):
        # Regenerate reader identities and all paths and verify input hashes.
        subprocess.run([sys.executable, "-B", str(PILOT/"compare.py"), str(DATA), "--check"],
                       check=True, stdout=subprocess.DEVNULL)
        for code in (13815, 40374):
            trials = json.loads((DATA/f"trials-{code}.json").read_text())["trials"]
            accepted = {r["id"] for r in json.loads((DATA/f"pool-{code}.json").read_text())["rows"]
                        if r["status"] == "integer"}
            for method in trials.values():
                for run in method:
                    path = run["path"]
                    self.assertEqual(len(path), len(set(path)))
                    self.assertLessEqual(len(path), 64)
                    self.assertFalse(accepted.intersection(path[:-1]))
                    if run["winner"] is None:
                        self.assertEqual(len(path), 64)
                        self.assertNotIn(path[-1], accepted)
                    else:
                        self.assertEqual(path[-1], run["winner"])
                        self.assertIn(run["winner"], accepted)

    def test_exact_prices_on_short_words(self):
        # An independent scanner check of the exported JSON convention.
        for code, expected in ((13815, 2), (40374, 22)):
            checks = json.loads((DATA/f"check-{code}.json").read_text())
            self.assertTrue(checks["accepted"])
            self.assertEqual(len(checks["results"]), expected)
            rows = tuple(divmod(code // 6**i % 6, 2) for i in range(6))
            images = [orbit(rows, x, 1)[-1] for x in range(256)]
            for record in checks["results"]:
                self.assertTrue(record["accepted"])
                w = json.loads((DATA/record["file"]).read_text())
                for x, y in enumerate(images):
                    self.assertLessEqual(x.bit_length(), price(w, x))
                    self.assertLessEqual(price(w, y), price(w, x))


if __name__ == "__main__":
    unittest.main()
