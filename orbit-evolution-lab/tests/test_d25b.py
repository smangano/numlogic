"""Integrity of the compact D2.5b experiment and reconstruction of individual trials."""
from collections import Counter
from copy import deepcopy
import unittest
from unittest.mock import patch

import d2
from oel import d2journal, d24check, d24lang, d24lean, d25b, d25bgen
from oel.__main__ import read


class GeneratedLearning(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.c = read(d2.EXAMPLES / "generated.json")
        cls.p = cls.c["plan"]
        cls.r = read(d2.EXAMPLES / "generated-learning.json")
        cls.cases = {c["task"]["name"]: c for c in cls.c["cases"]}

    def test_split_and_freeze(self):
        self.assertEqual(self.r["corpus_id"], d2journal.digest(self.c))
        self.assertEqual(self.r["training_id"], d2journal.digest({k: self.r[k]
                         for k in ("training","model","credits","deletions")}))
        train = {c["task"]["name"] for c in self.c["cases"] if c["split"] == "train"}
        test = set(self.cases)-train
        self.assertEqual(Counter(r["task"] for r in self.r["training"]), dict.fromkeys(train,3))
        self.assertEqual(Counter(r["task"] for r in self.r["runs"]), dict.fromkeys(test,12))
        self.assertTrue(all(r["method"] == "guided" for r in self.r["training"]))
        self.assertTrue(all(e["task"] in train for e in self.r["credits"]))
        self.assertLessEqual(set(self.r["deletions"]), train)
        # The policy-facing tables carry no fields from the answer key.
        for split in ("train","test"):
            tasks = d25b._tasks(self.c, split)
            self.assertTrue(all(set(t) == {"name","start","rows"} for t in tasks))

    def test_winner_sizes_and_paired_counts(self):
        jobs = {}
        for r in self.r["training"] + self.r["runs"]:
            if r["winner"] is not None:
                count = len(r["winner"]["clauses"])
                d25bgen.check_reference(r["winner"], count)
                self.assertGreaterEqual(count, self.cases[r["task"]]["size"])
                if r["method"] not in jobs:
                    jobs[r["method"]] = (self.cases[r["task"]]["task"], {"candidate":r["winner"]})
        self.assertEqual(set(jobs), set(self.p["methods"]))
        self.assertEqual(d25bgen.prove(list(jobs.values())), len(jobs))
        base = self.r["summary"]["guided"]
        for method in self.p["methods"]:
            runs = [r for r in self.r["runs"] if r["method"] == method]
            self.assertEqual(len({(r["task"],r["seed"]) for r in runs}),720)
            s = self.r["summary"][method]
            self.assertEqual(s["wins"]-base["wins"], s["method_only"]-s["guided_only"])
            self.assertEqual(s["wins"], sum(r["first"] is not None for r in runs))
            self.assertEqual(s["tasks"], len({r["task"] for r in runs if r["first"] is not None}))
            for key in ("wins","tasks","proposals","early","method_only","guided_only"):
                self.assertEqual(s[key], sum(x[method][key] for x in self.r["strata"].values()))

    def test_machine_coverage_is_distinct_from_paired_wins(self):
        solved = {m: {r["task"] for r in self.r["runs"] if r["method"] == m and r["winner"]}
                  for m in self.p["methods"]}
        union = set.union(*solved.values())
        self.assertEqual(Counter(self.cases[t]["size"] for t in union), {1: 90, 2: 13})
        self.assertFalse(any(any(self.cases[t]["reference"]["aux"]) for t in union))
        exclusive = {m: len(tasks.difference(*(s for other,s in solved.items() if other != m)))
                     for m, tasks in solved.items()}
        self.assertEqual(exclusive, dict(random=13, guided=5, cheap=4, winners=0, retained=3, shuffled=0))
        self.assertEqual(len(solved["retained"] - solved["guided"]), 17)
        self.assertEqual(len(solved["guided"] - solved["retained"]), 15)
        pairs = self.r["summary"]["retained"]
        self.assertEqual((pairs["method_only"], pairs["guided_only"]), (24, 23))

    def test_integer_tactic_fallback_still_requires_a_proof(self):
        task = self.cases["M0157"]["task"]
        trial = d25b.trace(self.c, self.r, "M0157", "guided", 2)
        jobs = [(task, {"candidate": trial["winner"]})]
        self.assertEqual(d24lean.replay(jobs, with_grind=True)[1], ["proved"])
        # The same proposition about all input words is true, but the bare
        # goal is not inductive. The checker must reject this certificate.
        bare = {"candidate": {"aux": [0, 0, 0], "clauses": []}}
        with self.assertRaisesRegex(RuntimeError, "error: `grind` failed"):
            d24lean.replay([(task, bare)], with_grind=True)

    def test_trace_and_prefix(self):
        with patch.object(d24check, "_z3", side_effect=AssertionError):
            for name in ("M1441", next(r["task"] for r in self.r["runs"] if r["winner"])):
                for j in (1,2):
                    histories = [d25b.trace(self.c, self.r, name, m, j) for m in self.p["methods"]]
                    self.assertEqual(len({r["seed"] for r in histories}), 1)
                    for r in histories[1:]:
                        self.assertEqual(r["log"][:10], histories[0]["log"][:10])
                        self.assertEqual(r["log"][:11], histories[1]["log"][:11])
            for e in self.r["credits"][:3]:
                row = next(x for x in self.r["training"] if x["task"]==e["task"] and x["seed"]==e["seed"])
                r = d25b.trace(self.c, self.r, e["task"], "guided", row["replica"])
                self.assertIn(r["winner"]["clauses"][e["clause"]-1],
                              r["log"][e["ancestor"]-1]["candidate"]["clauses"])

    def test_m0993_parity_example(self):
        machine = self.cases["M0993"]
        trial = d25b.trace(self.c, self.r, "M0993", "guided", 1)
        self.assertEqual(trial["first"], 27)
        self.assertEqual(trial["log"][26]["parents"], [25])
        self.assertEqual(trial["log"][24]["parents"], [4])
        forms = [machine["reference"], trial["winner"]]
        for p, expected in (([1, -1, 0, 0], [False, True]), ([1, -3, -3, 0], [True, False])):
            self.assertEqual([d24lang.holds(h["clauses"], p) for h in forms], expected)
        jobs = [(machine["task"], dict(candidate=h)) for h in forms]
        self.assertEqual(d24lean.render(jobs)[0],
                         (d2.EXAMPLES / "GeneratedM0993.lean").read_text())

    def test_m1629_repair_and_checked_source(self):
        machine = self.cases["M1629"]
        r = d25b.trace(self.c, self.r, "M1629", "guided", 1)
        self.assertEqual(r["first"],66)
        i = 66
        for parent in (45,18,15,4):
            row = r["log"][i-1]
            self.assertEqual(row["kind"],"repair")
            self.assertEqual(row["parents"],[parent])
            i = parent
        forms = [machine["reference"], r["winner"]]
        self.assertEqual([d24lang.holds(h["clauses"],[0,0,1,0]) for h in forms], [False,True])
        jobs = [(machine["task"],dict(candidate=h)) for h in forms]
        self.assertEqual(d24lean.render(jobs)[0],
                         (d2.EXAMPLES / "GeneratedM1629.lean").read_text())

    def test_reject_tampered_records(self):
        i, row = next((i,r) for i,r in enumerate(self.r["runs"]) if r["winner"] is not None)
        for key, val in (("solver",[]),("winner",None),("digest","a"*64),("seed",0),("votes",-1)):
            rows = self.r["runs"][:]
            rows[i] = dict(row, **{key:val})
            with self.subTest(key=key), self.assertRaises(ValueError):
                d25b.trace(self.c, dict(self.r,runs=rows), row["task"], row["method"], row["replica"])
        with self.assertRaises(ValueError):
            d25b.trace(self.c, dict(self.r,corpus_id=""), row["task"], row["method"], row["replica"])
        with self.assertRaises(ValueError):
            d25b.trace(self.c, self.r, "M1441", "guided", 3)

    def test_null_deletions_cannot_enable_a_fresh_solver(self):
        task = d25b._tasks(self.c,"train")[0]
        saved = dict(training=self.r["training"][:3], deletions={task["name"]: None})
        with patch.object(d24check, "solver_step", side_effect=AssertionError):
            with self.assertRaisesRegex(ValueError, "recorded deletions"):
                d25b._train(self.p, [task], saved, None)

    def test_evaluation_cannot_update_the_model(self):
        # Exercise the freeze guard without running any policies.
        def corrupt(plan, tasks, model, saved, progress):
            model["weights"]["retained"][0] += 1
            return [], {}
        train = {"model": deepcopy(self.r["model"])}
        with patch.object(d25b, "_train", return_value=(train, {})), \
                patch.object(d25b, "_evaluate", side_effect=corrupt):
            with self.assertRaisesRegex(RuntimeError,"changed during evaluation"):
                d25b._build(self.c, 1, False)
