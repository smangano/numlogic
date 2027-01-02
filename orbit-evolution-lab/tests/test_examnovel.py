"""Separation of finder results, Lean proofs and the public coverage test."""
from hashlib import sha256
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import examiner as gate, examnovel as trial, scanner
from oel.examsandbox import ExamError


class Protocol(unittest.TestCase):
    def test_disjoint_public_panels(self):
        codes = trial.panel()
        self.assertEqual(codes[:6], (5022, 28935, 13814, 40338, 13820, 40554))
        self.assertEqual(len(codes), len(set(codes)))
        self.assertEqual(len(codes), 30)
        self.assertIn(14247, codes[6:])
        for key in ("rule", "finder"):
            prompt = (trial.HERE / (key + ".txt")).read_text()
            for c in codes:
                self.assertNotRegex(prompt, rf"\b{c}\b")

    def test_cycle_obstructions(self):
        # These post-run illustrations are never inputs to the evaluator.
        examples = gate.load(trial.HERE / "cycles.json")
        self.assertEqual(tuple(e["code"] for e in examples), trial.MAIN)
        for example in examples:
            xs = example["cycle"]
            rows = scanner.table(trial.d222tasks.rows(example["code"]))
            self.assertEqual(scanner.orbit(rows, xs[0], len(xs)), xs + xs[:1])
            self.assertGreater(max(xs).bit_length() - min(xs).bit_length(), 1)

    def test_test_alone_never_counts_as_a_proof(self):
        code = trial.MAIN[0]
        valid = dict(code=code, data=[])
        with (patch.object(trial.search, "find", return_value=valid) as search,
              patch.object(trial.examprobe, "_evaluate", return_value="true"),
              patch.object(trial, "_bounded") as apply):
            with self.assertRaises(ValueError):
                trial.evaluate(None, None, b"", 0, True)
            search.assert_not_called()
            result = trial.evaluate(("path", None), None, b"", code, False)
            self.assertEqual((result["status"], result["stage"]), ("check-true", "diagnostic"))
            apply.assert_not_called()
            result = trial.evaluate(None, None, b"", code, True)
            self.assertEqual(result["status"], "proved")
            apply.assert_called_once_with(None, valid)
            apply.side_effect = ExamError("resource", "resident memory limit")
            result = trial.evaluate(None, None, b"", code, True)
            self.assertEqual((result["stage"], result["status"], result["data"]),
                             ("evidence", "resource", []))
            search.side_effect = ExamError("miss", "no data")
            result = trial.evaluate(None, None, b"", code, True)
            self.assertEqual((result["stage"], result["status"], result["data"]),
                             ("search", "miss", None))
            search.side_effect = ExamError("unavailable", "sandbox")
            with self.assertRaises(ExamError):
                trial.evaluate(None, None, b"", code, True)

    def test_evidence_settings_are_local_to_this_trial(self):
        with (TemporaryDirectory() as tmp, patch.object(trial, "Runner") as runner,
              patch.object(gate, "_build", return_value="audit") as build,
              patch.object(gate, "_audit") as audit, patch.object(gate, "_replay") as replay):
            trial._bounded((Path(tmp), "digest"), dict(code=5022, data=[[-3]]))
            self.assertEqual(runner.call_args.kwargs, dict(timeout=400, memory_mb=13000))
            term = build.call_args.args[2]
            self.assertIn("Submitted.check 5022 data0 = true := by decide +kernel", term)
            self.assertIn("fixed 5022 data0 test0", term)
            audit.assert_called_once_with("audit", ["test0", "bounded0"])
            replay.assert_called_once_with(runner.return_value, ["Evidence"])

    def test_frozen_records(self):
        frozen = trial.check_frozen()
        report = gate.load(trial.HERE / "results.json", 16 << 20)
        self.assertEqual((report["spent"], report["credit"]), (0, False))
        self.assertEqual((report["evidenceMiB"], report["evidenceSeconds"]), (13000, 400))
        self.assertEqual(tuple(report["main"]), trial.MAIN)
        self.assertEqual(tuple(report["controls"]), trial.panel()[6:])
        self.assertEqual([a["id"] for a in report["agents"]], list(trial.IDS))
        for a, inputs in zip(report["agents"], frozen):
            rule = trial._phases(inputs, "rule")[-1]
            self.assertEqual(a["status"], "accepted")
            self.assertEqual(rule["status"], "accepted")
            self.assertEqual(a["digest"], rule["digest"])
            self.assertEqual(trial._phases(inputs, "finder")[-1]["status"], "frozen")
            for part in ("main", "controls"):
                self.assertEqual([r["code"] for r in a[part]], report[part])
                for result in a[part]:
                    stage = result["stage"]
                    status = result["status"]
                    # Pin the historical observations. Replays on another host
                    # can legitimately hit a different time or memory limit.
                    self.assertEqual(stage, "search")
                    self.assertIsNone(result["data"])
                    if (a["id"], result["code"]) == ("R3", 14252):
                        self.assertEqual((status, result["diagnostic"]),
                                         ("resource", "wall time limit"))
                    else:
                        self.assertEqual(status, "miss")
        viewer = (trial.HERE.parents[3] / "wolfram/AlternativeRules.wl").read_text()
        for file in ("results.json", "frozen.json", "cycles.json", "rule.txt", "finder.txt"):
            self.assertIn(sha256((trial.HERE/file).read_bytes()).hexdigest(), viewer)

    def test_inconsistent_sources_are_rejected(self):
        from copy import deepcopy
        manifest = trial.check_frozen()
        for mutate in ("skipped", "hash", "extra", "reordered"):
            data = deepcopy(manifest)
            drafts = data[0]["drafts"]
            if mutate == "skipped":
                drafts.pop(0)
            elif mutate == "hash":
                drafts[0]["sha256"] = "0" * 64
            elif mutate == "extra":
                drafts.append(drafts[-1])
            else:
                drafts.reverse()
            with (patch.object(gate, "load", return_value=data), self.assertRaises(ValueError)):
                trial.check_frozen()


@unittest.skipUnless(os.getenv("OEL_EXAM_NATIVE") == "1", "requires isolated Lean")
class Replay(unittest.TestCase):
    def test_general_proofs(self):
        # Finder qualification and public scores depend on host resource limits.
        with gate.library() as bank:
            for agent in trial.check_frozen():
                rule = trial._phases(agent, "rule")[-1]
                if rule["status"] == "accepted":
                    with gate.admit(bank, trial.response(trial.HERE / rule["file"])) as (_, digest):
                        self.assertEqual(rule["digest"], digest)
