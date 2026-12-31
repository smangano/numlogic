"""Make the report, public inputs, kernel statements and Wolfram replay agree."""
from hashlib import sha256
import json
from unittest import TestCase
from unittest.mock import patch

from oel import d222c as experiment, d222c_lean as proof, d222tasks, scanner


class Archive(TestCase):
    @classmethod
    def setUpClass(cls):
        raw = (experiment.HERE / "report.json").read_bytes()
        cls.report = json.loads(raw)
        cls.target = next(c for c in cls.report["cases"] if c["code"] == 14247)
        cls.digest = sha256(raw).hexdigest()

    def test_frozen_inputs(self):
        self.assertEqual(self.digest, experiment.PIN)
        with patch.object(d222tasks, "catalog", side_effect=AssertionError("source lookup")):
            tasks = experiment.tasks()
        self.assertEqual(tasks, [{k: c[k] for k in ("code", "family", "rows")}
                                 for c in self.report["cases"]])
        viewer = (proof.LAB / "wolfram/D222cRediscovery.wl").read_text()
        self.assertIn(f'reportSHA="{self.digest}"', viewer)

    def test_rebuild(self):
        self.assertEqual(experiment.check(), self.report)

    def test_independent_replay(self):
        for case in self.report["cases"]:
            table = scanner.table(case["rows"])
            for r in case["runs"]:
                for step in r["trace"]:
                    x, n, m, terms = (step[k] for k in ("x", "n", "m", "terms"))
                    if x < 0:
                        self.assertEqual(r["solution"], terms)
                        self.assertEqual(r["status"], "closed")
                        continue
                    path = scanner.orbit(table, x, m)
                    self.assertLess(x, 2**n)
                    if r["seed"] == 0:
                        self.assertGreaterEqual(path[-1], 2**n)
                    else:
                        self.assertTrue(all(path[i] < 2**(n+d) for i, d in terms))
                        self.assertTrue(any(path[i+1] >= 2**(n+d) for i, d in terms))
                for deletion in r["deletions"]:
                    x, n, skip = (deletion[k] for k in ("x", "n", "i"))
                    if x < 0:
                        continue
                    path = scanner.orbit(table, x, r["depth"])
                    keep = [(i, d) for i, d in r["solution"] if i != skip]
                    self.assertTrue(all(path[i] < 2**(n+d) for i, d in keep))
                    self.assertTrue(any(path[i+1] >= 2**(n+d) for i, d in keep))

    def test_distinct_hypotheses(self):
        a, b, direct = self.target["runs"]
        self.assertNotEqual(a["trace"], b["trace"])
        for r in (a, b):
            self.assertEqual((r["equivalent"], r["return"]), (True, False))
            self.assertEqual(r["solution"], [[i, 0] for i in range(14)])
            self.assertEqual(len(r["deletions"]), 13)
            self.assertTrue(all(d["x"] >= 0 for d in r["deletions"]))
        self.assertEqual(direct["depth"], 18)
        self.assertTrue(direct["return"])
        self.assertEqual(direct["trace"][13]["x"], 48260)
        self.assertTrue(all(r["status"] == "limit" for c in self.report["cases"]
                            if c != self.target for r in c["runs"]))

    def test_lean_sources(self):
        sources = proof.sources(self.report)
        self.assertEqual(len(sources), 2)
        for name, (source, _) in sources.items():
            self.assertEqual(source, (experiment.HERE / (name+".lean")).read_text())
            if "Learned" in name:
                self.assertIn("preserve flushes", source)
                self.assertNotIn("D222cDirect", source)
                self.assertNotIn("by_return", source)
        checks, targets = proof.witnesses(self.report)
        self.assertEqual(len(targets), 30)
        self.assertEqual(checks, (experiment.HERE / "D222cWitnesses.lean").read_text())
        for bad in ([], [[1, 0]], [[0, 0], [1, 3]], [[0, 0], [True, 0]], [[0, 0], [0, 0]]):
            with self.assertRaises(ValueError):
                proof._guards(bad, 2)
