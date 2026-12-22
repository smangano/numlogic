"""Reproduce frozen development sampling and audit the public background summary."""

import json
from tempfile import TemporaryDirectory
from pathlib import Path
import unittest
from unittest.mock import patch

import background as bg
from oel.driver import check, produce


class BackgroundTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = json.loads((bg.ROOT / "protocol/calibration.json").read_bytes())
        cls.report = json.loads((bg.ROOT / "examples/background.json").read_bytes())

    def test_frozen_sample(self):
        self.assertEqual(self.report["hashes"], bg.verify())
        sample = bg.population(self.plan)
        self.assertEqual(sample, self.report["population"])
        self.assertEqual(len(set(sample["sample"])), self.plan["baseline"]["tables"])
        self.assertFalse(set(sample["excluded_groups"]) & set(sample["families"]))
        census = {r["code"]: r for r in bg.proof_data.population()}
        for code in sample["sample"]:
            self.assertEqual(census[code]["split"], "development")
            for excluded in self.plan["controls"]:
                self.assertNotEqual(census[code]["family"], census[excluded]["family"])

    def test_all_recorded_packets_and_split(self):
        records = self.report["records"]
        self.assertEqual([r["code"] for r in records], self.report["population"]["sample"])
        self.assertEqual(bg.summarize(records), self.report["summary"])
        for row in records:
            data = bg.scan.transitions(row["code"])
            rows = bg.table(data)
            self.assertEqual(bg.width_pass(rows), row["width"])
            for method in bg.PRODUCERS:
                attempts = row[method]["attempts"]
                proposals = self.plan["baseline"][method]
                for i, attempt in enumerate(attempts):
                    self.assertEqual(i, attempt["index"])
                    args = proposals[i]
                    candidate = dict(format=bg.CLAIM, rows=data, method=method, args=args)
                    packet = produce(candidate, self.plan["probes"])
                    self.assertEqual(bg.digest(packet), attempt["evidence_sha256"])
                    if method == "weighted" and packet["kind"] == "proof":
                        # Full Lean replays run in background.py, not in this smoke test.
                        self.assertEqual(attempt["checker"], "lean")
                    else:
                        result = check(candidate, packet)
                        self.assertEqual(result["verdict"], attempt["verdict"])
                    if method == "counter" and attempt["verdict"] != "verified":
                        if row[method]["status"] != "timeout":
                            self.assertEqual(list(bg.intermediate(rows, args)), attempt.get("partial", []))
                if row[method]["status"] == "verified":
                    self.assertEqual(attempts[-1]["verdict"], "verified")
                    self.assertLessEqual(row[method]["cpu_ms"], 1000*self.report["seconds"])
                elif row[method]["status"] != "timeout":
                    self.assertEqual(len(attempts), len(proposals))
                    self.assertTrue(all(a["verdict"] != "verified" for a in attempts))

    def test_late_proof_has_no_credit(self):
        def delayed(folder, claim, probes):
            folder.mkdir(parents=True)
            bg.save(folder / "evidence.json", {})
            return dict(result=dict(verdict="verified", checker="finite"),
                        production_ms=1000, checking_ms=1000)
        with TemporaryDirectory() as folder, patch.object(bg, "record", delayed), \
                patch.object(bg, "cpu", side_effect=[0, 0, 2]):
            result = bg.slot(Path(folder), (), "binary", {"binary": [{}], "seconds": 1}, [])
        self.assertEqual(result["status"], "timeout")
        self.assertEqual(result["overrun_ms"], 1000)
        self.assertFalse(result["partial"])
