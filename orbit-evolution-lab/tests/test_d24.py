"""D2.4 search, isolation, replay and negative controls."""
from copy import deepcopy
from itertools import combinations
import json
import shutil
import unittest
from unittest.mock import patch

import d2
from oel import d2journal, d24, d24check, d24lang, d24lean, d24search
from oel.__main__ import read


def plan():
    return read(d2.EXAMPLES / "evolution-plan.json")


def report():
    return read(d2.EXAMPLES / "evolution.json")


class Language(unittest.TestCase):
    def test_d23_transfer_and_padding(self):
        task = d24lang.from_claim("Doubling", read(d2.EXAMPLES / "weak-07.json"))
        self.assertEqual(task, plan()["tasks"][1])
        self.assertIsNot(task["rows"][0][1], task["rows"][2][1])
        self.assertEqual(d24lang.trace(task, [0, 0, 1], [1, 1, 0]),
                         [[0, 0, 3, 0], [0, 1, 6, 1], [0, 3, 12, 2], [0, 6, 25, 2]])
        for w in ([True], [2], [-1], None, [0]*17):
            with self.assertRaises(ValueError):
                d24lang.validate_word(w)
        with self.assertRaises(ValueError):
            d24lang.from_claim("bad", read(d2.EXAMPLES / "claim.json"))

    def test_bounds(self):
        p = plan()
        for kw in [dict(budget=True), dict(budget=0), dict(seeds=[0, 0]), dict(seeds=[False]),
                   dict(tasks=p["tasks"]*2), dict(methods=["guided"]), dict(coach="previous")]:
            with self.subTest(kw=kw), self.assertRaises(ValueError):
                d24.validate_plan(dict(p, **kw))
        for c in [[2, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 2, 2],
                  [1, True, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0], [-1, 5, 0, 0, 0, 0]]:
            with self.assertRaises(ValueError):
                d24lang.validate_candidate(dict(aux=[0, 0, 0], clauses=[c]))

    def test_hand_certificates_and_false_controls(self):
        p = plan()
        self.assertEqual(d24.controls(p, read(d2.EXAMPLES / "evolution-controls.json"))["controls"], 8)
        self.assertEqual([d24check.counterexample(t) for t in p["tasks"]], [None]*6 + [[], [0, 0]])
        with self.assertRaises(ValueError):
            d24.controls(p, [])

    def test_stale_step_after_changing_auxiliary(self):
        task = plan()["tasks"][5]
        original = dict(aux=[1, 0, 0], clauses=[[-1, 0, -1, 1, 0, 0]])
        edge = dict(before=[0, 0, 0, 0], bit=0, after=[0, 1, 1, 0])
        self.assertTrue(d24check.valid_failure(task, original, edge))
        self.assertFalse(d24check.valid_failure(task, dict(original, aux=[1, 1, 0]), edge))
        self.assertFalse(d24check.valid_failure(task, original, dict(edge, bit=False)))

    @unittest.skipUnless(shutil.which("z3"), "Z3 is needed for a fresh search only")
    def test_solver_for_edges_beyond_grid_and_success(self):
        outside = dict(name="far", start=[0, 0, 1], rows=[[0, [2, 0, -8], [0, 1, 0]]]*4)
        result = d24check.assess(outside, d24lang.BARE)
        self.assertEqual((result["stage"], result["status"]), ("solver", "step"))
        self.assertTrue(d24check.valid_failure(outside, d24lang.BARE, result["step"]))
        self.assertGreater(result["step"]["before"][1], 3)
        p = plan()
        for t, e in zip(p["tasks"], read(d2.EXAMPLES / "evolution-controls.json")):
            if "candidate" in e:
                self.assertIsNone(d24check.solver_step(t, e["candidate"]))

    def test_bad_solver_aborts(self):
        t = plan()["tasks"][0]
        with patch.object(d24check, "_z3", side_effect=["sat", "sat\n((s 0) (b 0))"]):
            with self.assertRaisesRegex(ValueError, "incomplete"):
                d24check.assess(t, d24lang.BARE)
        with patch.object(d24check.subprocess, "run", side_effect=OSError("missing")):
            with self.assertRaisesRegex(RuntimeError, "executable"):
                d24check.assess(t, d24lang.BARE)


class Search(unittest.TestCase):
    def test_all_clause_deletions_and_ratio_source(self):
        r = report()
        audit = read(d2.EXAMPLES / "evolution-deletions.json")
        self.assertEqual(audit["report_id"], d2journal.digest(r))
        tasks = {t["name"]: t for t in r["plan"]["tasks"]}
        uses = {(x["task"], x["method"], x["seed"], x["first"]): x["winner"]
                for x in r["runs"] if x["winner"] is not None}
        reduced = {}
        for group in audit["groups"]:
            task = tasks[group["task"]]
            p = group["candidate"]
            for use in group["uses"]:
                self.assertEqual(uses.pop((task["name"], *use)), p)
            k = len(p["clauses"])
            self.assertEqual([s["keep"] for s in group["subsets"]],
                             [list(x) for n in range(k) for x in combinations(range(1,k+1), n)])
            for test in group["subsets"]:
                part = dict(p, clauses=[p["clauses"][j-1] for j in test["keep"]])
                if test["status"] == "step":
                    self.assertTrue(d24check.valid_failure(task, part, test["step"]))
                else:
                    self.assertEqual(test["status"], "proved")
                    job = (task, dict(candidate=part))
                    reduced[d2journal.encode(job)] = job
            if task["name"] == "Ratio" and ["guided", 1, 33] in group["uses"]:
                self.assertEqual([s["keep"] for s in group["subsets"] if s["status"] == "proved"],
                                 [[1, 2]])
                source = d24lean.render([(task, dict(candidate=c)) for c in
                                        [p, dict(p, clauses=p["clauses"][:2])]])[0]
                self.assertEqual(source, (d2.EXAMPLES / "EvolutionRatio.lean").read_text())
        self.assertFalse(uses)
        self.assertEqual(d24._batch(list(reduced.values())), audit["distinct_reductions"])

    def test_every_frozen_attempt_and_all_native_certificates(self):
        p, r = plan(), report()
        with patch.object(d24check, "_z3", side_effect=AssertionError):
            result = d24.verify(p, r, replay=True)
        self.assertEqual(result["replayed"], 15)
        self.assertEqual(result["runs"], 96)
        self.assertEqual(result["wins"], dict(enumerate=8, random=8, evolve=8, guided=12))
        self.assertEqual(sum(len(u["log"]) for u in r["runs"]), 5485)
        self.assertEqual(json.loads(d24.encode(r)), r)

    def test_schedule_and_preserved_injections(self):
        runs = {(u["task"], u["seed"], u["method"]): u for u in report()["runs"]}
        for (task, seed, method), run in runs.items():
            self.assertEqual(len(run["log"]), run["first"] or 80)
            if method not in ("evolve", "guided"):
                continue
            random_rows = runs[task, seed, "random"]["log"]
            for i, row in enumerate(run["log"], 1):
                self.assertTrue(all(1 <= x < i for x in row["parents"]))
                if i != 1 and (i < 10 or i % 10 == 0):
                    self.assertEqual(row["kind"], "fresh")
                    if i <= len(random_rows):
                        self.assertEqual(row["candidate"], random_rows[i-1]["candidate"])
                if i % 10 == 1 and i > 1:
                    self.assertIn(i-1, row["parents"])
                if row["kind"] == "cross":
                    self.assertEqual(len(set(row["parents"])), 2)
                if method == "evolve":
                    self.assertNotEqual(row["kind"], "repair")
            self.assertEqual(len(set(run["archive"])), len(run["archive"]))
            self.assertEqual(len(run["archive"]),
                             len({d24search._cell(x["candidate"]) for x in run["log"]}))

    def test_template_rejects_altered_evidence_or_ancestry(self):
        # A small deterministic fixture avoids repeating the full search.
        p = dict(plan(), tasks=[plan()["tasks"][4]], seeds=[0], budget=16)
        expected = d24.run(p)
        self.assertIsNot(expected["runs"][0]["log"][0]["candidate"],
                         expected["runs"][1]["log"][0]["candidate"])
        self.assertEqual(d24.verify(p, expected)["replayed"], 0)
        for field, value in (("parents", []), ("score", 99999), ("kind", "fresh"),
                             ("i", True), ("candidate", d24lang.BARE)):
            altered = deepcopy(expected)
            altered["runs"][-1]["log"][10][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                d24.verify(p, altered)
        for field in ("plan_id", "summary", "controls", "runs", "distinct"):
            with self.assertRaises(ValueError):
                d24.verify(p, dict(expected, **{field: None}))
        with self.assertRaises(ValueError):
            d24.verify(dict(p, budget=17), expected)

    def test_a_falsified_success_is_subject_to_lean(self):
        t = dict(name="far", start=[0, 0, 1], rows=[[0, [2, 0, -8], [0, 1, 0]]]*4)
        p = dict(plan(), tasks=[t], seeds=[0], budget=1)
        with patch.object(d24check, "solver_step", return_value=None):
            # Simulate a dishonest solver reporting a provisional winner.
            forged = d24._build(p, replay=False)
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                d24.run(p)
        self.assertEqual(d24.verify(p, forged)["mode"], "integrity")
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            d24.verify(p, forged, replay=True)
        with patch.object(d24lean, "replay", return_value=("", [])):
            with self.assertRaises(ValueError):
                d24.verify(p, forged, replay=True)
