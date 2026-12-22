"""Exercise M13 barriers and accounting using only small public controls."""

from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import discovery as d
import discovery_report as report
from oel.generate import proposal
from oel.scanner import table
from oel.shapes import num, pairwise
from oel.engine import evaluate_proposal


class DiscoveryTests(unittest.TestCase):
    def test_protocol(self):
        p = d.manifest()
        self.assertEqual(p["methods"], d.calibrate.PLAN["methods"])
        self.assertEqual(p["seconds"], 20)
        rows = p["schedule"]
        self.assertEqual(len({t["machine"] for t in rows}), 19)
        self.assertEqual(len({t["group"] for t in rows}), 11)
        self.assertEqual(Counter(t["cohort"] for t in rows), {"rapid": 14, "growing": 5})
        self.assertEqual([t["position"] for t in rows], list(range(1, 20)))
        for task in rows:
            spec = d.request_for(p, task, "Reset", {"Reset": ["ignore"]})
            self.assertEqual(set(spec), {"data","method","seconds","probes","audit","seed","library"})
            self.assertEqual(spec["library"], [])
        with patch.object(d, "FROZEN", "0"*64), self.assertRaises(ValueError):
            d.manifest()

    def test_resume_after_commit_and_orphan(self):
        plan = dict(seconds=30, methods=d.calibrate.PLAN["methods"],
                    schedule=[dict(position=i, machine=str(code), seed=1900+i)
                              for i, code in enumerate([20918, 29127], 1)])
        original = d.request_for

        def limited(*args):
            return dict(original(*args), work_limit=11)

        with TemporaryDirectory() as td, patch.object(d, "request_for", limited):
            a, b = [Path(td) / folder for folder in ("normal", "restart")]
            a.mkdir()
            b.mkdir()
            self.assertEqual(d.run_schedule(a, plan, {"slots": {}}), "complete")
            self.assertEqual(d.run_schedule(b, plan, {"slots": {}}, interrupt_after=1), "interrupted")
            state = json.loads((b / "checkpoint.json").read_text())
            # A log made it to disk but its parent was stopped before recording the digest.
            lost = state["slots"].pop("01-Inherit")
            d.recover(b, plan, state)
            self.assertEqual(lost["sha256"], state["slots"]["01-Inherit"]["sha256"])
            with patch.object(d, "launch", wraps=d.launch) as worker:
                self.assertEqual(d.run_schedule(b, plan, state), "complete")
                self.assertEqual(worker.call_count, 5)
            d.validate_checkpoint(b, plan, state)
            for key in state["slots"]:
                r, s = [d.load_raw(out, key) for out in (a, b)]
                self.assertEqual(r["request"], s["request"])
                self.assertEqual(report.untimed(r["result"]["attempts"]),
                                 report.untimed(s["result"]["attempts"]))
                self.assertEqual(r["result"].get("library"), s["result"].get("library"))
            self.assertTrue(d.load_raw(b, "02-Inherit")["request"]["library"])
            state["slots"]["01-Inherit"]["library"] = []
            with self.assertRaisesRegex(ValueError, "checkpoint"):
                d.validate_checkpoint(b, plan, state)

    def test_stop_even_on_unchecked_late_packet(self):
        for fixed, item in [(False, {"packet":{"kind":"proof"}}),
                            (True, {"kind":"weighted","evidence":{"kind":"proof"}}),
                            (True, {"kind":"width","evidence":{"binding":[]}})]:
            self.assertTrue(d.proof_pending(dict(verdict="timeout", attempts=[item]), fixed))
        self.assertFalse(d.proof_pending(dict(verdict="timeout",
                            attempts=[dict(kind="width", evidence={"seed":7})]), True))

    def test_signature_is_only_a_diagnostic(self):
        rows = table(d.calibrate.scan.transitions(321))
        claims = []
        for floor in [5, 6]:
            item = proposal(["main", ["split", pairwise(0, "add", 1, "max"),
                                     num(5), num(2), num(floor)]])
            evaluate_proposal(rows, item, d.calibrate.PLAN["probes"])
            self.assertEqual(item["survived"], 50)
            claims.append(item)
        self.assertEqual(claims[0]["signature"], claims[1]["signature"])
        self.assertEqual([a["verdict"] for a in claims], ["verified", "refuted"])
        self.assertEqual(claims[1]["result"]["trace"][0], "64")

    def test_window_scope(self):
        config = dict(weights=[1]*16, gap=4, extra=2, delay=3)
        self.assertTrue(report.old_window_range(315, config))
        self.assertFalse(report.old_window_range(315, dict(config, delay=4)))
        self.assertTrue(report.old_window_range(1494, dict(config, delay=4)))
        self.assertFalse(report.old_window_range(1494, dict(config, extra=3)))

    def test_archive_and_tamper_detection(self):
        plan = d.manifest()
        base = d.ROOT / "examples" / "m13"
        state = json.loads((base / "checkpoint.json").read_text())
        archive = {k: json.loads((base / (k + ".json")).read_text()) for k in state["slots"]}
        snapshot = report.snapshot(plan, state, archive)
        self.assertEqual(snapshot, json.loads((base.parent / "discovery.json").read_text()))
        self.assertEqual(snapshot["decision"], "stop")
        self.assertEqual(len(snapshot["slots"]), 95)
        self.assertEqual(sum(s["attempted"] for s in snapshot["slots"]), 2297434)
        example = next(x for r in archive.values() for x in r["outside"].values())
        seed = example["seed"]
        example["seed"] = -1
        with self.assertRaisesRegex(ValueError, "coverage witness"):
            report.snapshot(plan, state, archive)
        example["seed"] = seed
        archive["01-Random"]["slot"]["machine"] = "315"
        with self.assertRaisesRegex(ValueError, "mislabeled"):
            report.snapshot(plan, state, archive)
