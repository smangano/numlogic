"""Bounded evidence and rejection after the small test in saved runs."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orbitlab import Rule, RunPlan, compare, export_pair, inspect_run, replay_export, start_run


ROOT = Path(__file__).resolve().parents[1]
# Both repeat below 8. At 8 the first rule goes to 9 and the second stays at 8.
REJECTED = tuple(Rule(str(k), ["or", "x", ["shr", "x", k]]) for k in (3, 4))


class BoundedRunTests(unittest.TestCase):
    def test_rejection_stops_at_the_boundary_and_limits_only_stored_evidence(self):
        plan = RunPlan(REJECTED, 1, 16, 2, small_cutoff=8, stop_on_reject=True,
                       evidence_limit=1, focus_seed=7)
        # Both rules fix every small state, so inputs >= 8 could only be extra probes.
        visited = set()
        step = Rule.step

        def observed_step(rule, value):
            visited.add(value)
            return step(rule, value)

        with patch.object(Rule, "step", observed_step):
            report = plan.evaluate(0)
        self.assertEqual(visited, set(range(8)))
        self.assertEqual(report["format"], "orbit-lab.baseline.v1")
        self.assertEqual((report["cutoff"], report["outcome"]), (8, "not_tested"))
        self.assertEqual(report["baseline"]["outcome"], "both_fail")
        self.assertIs(report["hit"], False)
        self.assertEqual(report["same_values_below"], 8)
        self.assertIsNone(report["first_different_input"])
        small = compare(*REJECTED, 8, 2, focus_seed=7, evidence_limit=1)
        for side in ("parent", "child"):
            self.assertEqual(report[side], small[side])
            self.assertEqual(report[side]["miss_count"], 6)
            self.assertEqual([m["seed"] for m in report[side]["misses"]], ["2"])
            self.assertEqual(report["focus"][side]["trace"]["states"], ["7", "7"])

    def test_evidence_limit_and_early_stop_are_independent(self):
        for limit in (None, 2):
            with self.subTest(limit=limit):
                plan = RunPlan(REJECTED, 1, 16, 2, small_cutoff=8, evidence_limit=limit)
                full = plan.evaluate(0)
                self.assertEqual(full, compare(*REJECTED, 16, 2, small_cutoff=8, evidence_limit=limit))
                self.assertEqual(full["first_different_input"], "8")
                stopped = RunPlan(REJECTED, 1, 16, 2, small_cutoff=8, evidence_limit=limit,
                                  stop_on_reject=True).evaluate(0)
                self.assertEqual(len(stopped["parent"]["misses"]), limit or 6)
                self.assertEqual(stopped["focus"]["parent"]["seed"], "2")

    def test_eligible_or_unresolved_pairs_still_test_every_seed(self):
        shifts = tuple(Rule.from_json((ROOT / "examples" / f"shift-{k}.json").read_text(encoding="utf-8"))
                       for k in (2, 3))
        unknown = tuple(Rule(op, [op, "x", 4]) for op in ("shl", "shr"))
        for pair, hit in [(shifts, True), (unknown, None)]:
            with self.subTest(hit=hit), TemporaryDirectory() as folder:
                db = Path(folder) / "test.sqlite"
                plan = RunPlan(pair, 1, 16, 2, small_cutoff=8, max_bits=4, evidence_limit=1,
                               stop_on_reject=True)
                counts = start_run(db, plan)["counts"]
                self.assertEqual(counts["eligible" if hit else "unresolved"], 1)
                self.assertEqual(counts["rejected"], 0)
                doc = export_pair(db, 0)
                report = doc["comparison"]
                self.assertEqual(report, compare(*pair, 16, 2, small_cutoff=8, max_bits=4, evidence_limit=1))
                self.assertEqual(report["format"], "orbit-lab.comparison-summary.v1")
                self.assertEqual(report["parent"]["tested"], 14)
                self.assertIs(replay_export(doc)["hit"], hit)

    def test_one_failed_side_suffices_even_if_the_other_is_unknown(self):
        pair = tuple(Rule(str(k), ["shl", "x", k]) for k in (0, 1))
        r = RunPlan(pair, 1, 16, 2, small_cutoff=4, max_bits=2, stop_on_reject=True).evaluate(0)
        self.assertEqual((r["baseline"]["parent"], r["baseline"]["child"]), ("fail", "unknown"))
        self.assertEqual(r["baseline"]["outcome"], "inconclusive")
        self.assertEqual((r["outcome"], r["child"]["unknown_count"]), ("not_tested", 2))
        self.assertIs(r["hit"], False)

    def test_invalid_budgets_are_rejected_before_running(self):
        for settings in [{"evidence_limit": x} for x in (0, -1, True, 1.5, 2**53)] + [
            {"stop_on_reject": True}, {"stop_on_reject": 1, "small_cutoff": 4},
            {"stop_on_reject": True, "small_cutoff": 4, "focus_seed": 4},
        ]:
            with self.subTest(settings=settings), self.assertRaises(ValueError):
                RunPlan(REJECTED, 1, 16, 2, **settings)

    def test_cli_resume_checks_both_settings_and_replays_rejected_proposals(self):
        def command(*args, reject=False):
            result = subprocess.run([sys.executable, "-B", "-m", "orbitlab", *args],
                                    cwd=ROOT, capture_output=True, encoding="utf-8", timeout=15)
            if reject:
                self.assertEqual((result.returncode, result.stdout), (2, ""))
                self.assertNotIn("Traceback", result.stderr)
                return
            self.assertEqual(result.returncode, 0, result.stderr)
            return json.loads(result.stdout)

        with TemporaryDirectory() as folder:
            db = Path(folder) / "bounded.sqlite"
            options = ("--stop-on-reject", "--evidence-limit", "1")
            settings = ("--generate", "configs/demo.json", "--cutoff", "32", "--small-cutoff", "4",
                        "--deadline", "4", *options)
            paused = command("run", db, "--count", "2", "--max-batches", "1", *settings)
            budgets = paused["manifest"]["budgets"]
            self.assertIs(budgets["stop_on_reject"], True)
            self.assertEqual(budgets["evidence_limit"], 1)
            command("resume", db, "--no-stop-on-reject", reject=True)
            command("resume", db, "--evidence-limit", "2", reject=True)
            self.assertEqual(inspect_run(db), paused)
            result = command("resume", db, *options)
            self.assertEqual(result["counts"]["outcomes"]["not_tested"], 1)
            self.assertEqual(result["counts"]["outcomes"]["both_fail"], 1)
            doc = command("export", db, "--index", "1")
            self.assertEqual(doc["comparison"]["cutoff"], 4)
            self.assertEqual(doc["manifest"]["budgets"]["cutoff"], 32)
            direct = command("compare", "--index", "1", *settings)
            direct.pop("generator")
            self.assertEqual(doc["comparison"], direct)
        self.assertEqual(replay_export(doc)["outcome"], "not_tested")
