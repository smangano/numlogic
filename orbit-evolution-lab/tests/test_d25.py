"""D2.5 training separation, replay, matched trials and the public proof."""
from collections import Counter
from copy import deepcopy
import json
import unittest
from unittest.mock import patch

import d2
from oel import d2journal, d24, d24check, d24lean, d24search, d25, d25labels, d25model
from oel.__main__ import read


class Learning(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = read(d2.EXAMPLES / "learning-plan.json")
        cls.source = read(d2.EXAMPLES / "evolution.json")
        cls.audit = read(d2.EXAMPLES / "evolution-deletions.json")
        cls.report = read(d2.EXAMPLES / "learning.json")
        cls.tasks = {t["name"]: t for t in cls.source["plan"]["tasks"]}

    def test_feature_map_and_exact_centroid(self):
        example = dict(clauses=[[1, -1, 2, 0, 2, 1], [-1, 1, 0, 1, 0, 0]])
        self.assertEqual(d25model.features(example), [0,0,1,1,0,1,1,1,1,0,1,0])
        self.assertEqual(d25model._weights([[1,0], [1,0], [0,1], [0,1]], {0}),
                         [667, -667])
        self.assertEqual(d25model._per_mille(1, 16), 63)
        self.assertEqual(d25model._per_mille(-1, 16), -63)
        self.assertEqual(d25model._weights([], set()), [0]*len(d25model.FEATURES))

    def test_shuffling_preserves_winners_and_counts_per_task(self):
        rows = d25labels.examples(self.source, self.audit, [])
        labels = d25model._labels(rows)
        wins = {i for i, r in enumerate(rows) if r["winner"]}
        self.assertEqual(labels["winners"], wins)
        for key in ("retained", "shuffled"):
            self.assertTrue(wins <= labels[key])
            self.assertEqual(Counter(rows[i]["task"] for i in labels[key] - wins),
                             {"Ratio": 5, "Doubling": 1})
        self.assertNotEqual(labels["shuffled"], labels["retained"])

    def test_models_after_physical_removal_of_held_out_runs(self):
        for model in self.report["models"]:
            held, training = model["held"], model["training"]
            src = dict(self.source, runs=[r for r in self.source["runs"] if r["task"] not in held])
            audit = dict(self.audit, report_id=d2journal.digest(src),
                         groups=[g for g in self.audit["groups"] if g["task"] not in held])
            rows = d25labels.examples(src, audit, [])
            self.assertEqual(d25model.fit(rows, held, training), model)
            with self.assertRaisesRegex(ValueError, "test task"):
                d25model.fit(rows+[dict(task=held[0])], held, training)

    def test_reject_bad_plan_or_history(self):
        for key, val in [("budget", True), ("budget", 81), ("seeds", [0, 4]),
                         ("groups", [[t] for t in self.tasks]), ("methods", ["guided"]),
                         ("seeds", [4,4]), ("seeds", [True]), ("source", "0"*64)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                d25.validate(dict(self.plan, **{key: val}), self.source, self.audit)
        for source, audit in [(dict(self.source, runs=[]), self.audit),
                              (self.source, dict(self.audit, groups=[]))]:
            with self.assertRaises(ValueError):
                d25.validate(self.plan, source, audit)

    def test_replay_all_without_a_solver(self):
        with patch.object(d24check, "_z3", side_effect=AssertionError):
            result = d25.verify(self.plan, self.source, self.audit, self.report, replay=True)
        self.assertEqual(result["runs"], 144)
        self.assertEqual(result["proofs"], 21)
        self.assertEqual(result["wins"], dict(random=10, guided=14, cheap=16,
                                             winners=15, retained=16, shuffled=14))
        self.assertEqual(json.loads(d24.encode(self.report)), self.report)
        self.assertEqual(self.report["summary"]["winners"]["retained_only"], [["Ratio", 7]])
        self.assertFalse(self.report["summary"]["winners"]["comparison_only"])

    def test_unchanged_guided_engine_and_paired_draws(self):
        runs = {(r["task"], r["seed"], r["method"]): r for r in self.report["runs"]}
        for (name, seed, method), r in runs.items():
            if method == "random":
                self.assertEqual(r["votes"], [])
                continue
            if method == "guided":
                neutral = d24search.search(self.tasks[name], method, seed, 80, d24._recorded(r))
                self.assertEqual(dict(neutral, votes=r["votes"]), r)
            guided = runs[name, seed, "guided"]
            self.assertEqual(r["log"][:11], guided["log"][:11])
            for row, fresh in zip(r["log"], runs[name, seed, "random"]["log"]):
                if row["i"] % 10 == 0:
                    self.assertEqual(row["candidate"], fresh["candidate"])
            for i, row in enumerate(r["log"], 1):
                if i > 1 and i % 10 == 1:
                    self.assertEqual(row["parents"][0], i-1)
            for i, a, b, default, chosen, x, y in r["votes"]:
                self.assertEqual(r["log"][i-1]["parents"][0], chosen)
                self.assertEqual(chosen, a if x > y else b if x < y else default)
                self.assertIn(default, (a, b))
                self.assertGreaterEqual(i, 12)
                self.assertNotIn(i % 10, (0, 1))

    def test_forged_training_and_votes_rejected(self):
        # A prefix of the saved trials isolates these checks from Z3 and Lean.
        plan = dict(self.plan, seeds=[4], budget=12)
        saved = [r for r in self.report["runs"] if r["seed"] == 4]
        with patch.object(d25, "train", return_value=self.report["models"]), \
                patch.object(d25labels, "credits", return_value=self.report["credits"]):
            actual = d25._build(plan, self.source, self.audit, saved=saved, replay=False)
            for key in ("weights", "vote", "parent", "outcome"):
                fake = deepcopy(actual)
                run = next(r for r in fake["runs"] if r["votes"])
                if key == "weights":
                    fake["models"][0]["weights"]["retained"][0] += 1
                elif key == "vote":
                    run["votes"][0][5] += 1
                elif key == "parent":
                    run["log"][-1]["parents"][0] = 0
                else:
                    fake["summary"]["guided"]["wins"] += 1
                with self.subTest(key=key), self.assertRaises(ValueError):
                    d25.verify(plan, self.source, self.audit, fake)

    def test_two_phases_checked_source(self):
        wins = [r for r in self.report["runs"] if r["task"] == "Two phases" and r["winner"]]
        self.assertEqual([(r["method"], r["seed"], r["first"]) for r in wins], [("cheap", 6, 46)])
        request = (self.tasks["Two phases"], {"candidate": wins[0]["winner"]})
        self.assertEqual(d24lean.render([request])[0],
                         (d2.EXAMPLES / "LearningTwoPhases.lean").read_text())
