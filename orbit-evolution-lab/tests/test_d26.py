"""D2.6 protocol, policy isolation and transcript checks. CI replays the full panels."""
from collections import Counter
from copy import deepcopy
import unittest
from unittest.mock import patch

import d2
from oel import d2journal, d24check, d24lang as lang, d24lean, d25bmin, d25c, d26, d26rules as rules
from oel.__main__ import read


class Transfer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.a = read(d2.EXAMPLES / "d26-train.json")
        cls.b = read(d2.EXAMPLES / "d26-test.json")
        cls.lib = cls.a["library"]

    def test_freeze_and_disjoint_splits(self):
        self.assertEqual(d2journal.digest(self.a), self.b["train_id"])
        self.assertEqual(self.b["train_id"],
                         "e3f97624151a8cad1c970c0b7ac37ddac6b33b903dec3284b2ad73ea1c384fbf")
        def directions(cases):
            return {tuple(c["reference"]["clauses"][0][1:3]) for c in cases}
        a, b = self.a["cases"], self.b["cases"]
        self.assertEqual((len(a), len(b)), (100, 100))
        self.assertFalse(directions(a) & directions(b))
        self.assertEqual(len({c["family"] for c in a+b}), 200)
        self.assertEqual(rules.learn([c["task"] for c in a]), self.lib)
        self.assertEqual(len(rules.RECIPES), 325)
        self.assertEqual([q["gain"] for q in self.lib], [47, 29, 13, 3, 2, 2])
        self.assertEqual(self.b["summary"], d26.summary(b))

    def test_orientation_and_training_cone(self):
        self.assertEqual(rules.direction([(1, 2), (5, 4)], (0, 1, -1)), (-2, -1))
        self.assertIsNone(rules.direction([(1, 2)], (0, 0, -1)))
        for c in self.a["cases"] + self.b["cases"]:
            atom = c["reference"]["clauses"][0]
            self.assertNotIn(tuple(atom), d25c.atoms(False))
            self.assertTrue(rules.sufficient(c["task"], atom))
            bad = dict(c["task"], rows=[[0, [0, 0, 1], [0, 0, 0]]]*4)
            self.assertFalse(rules.sufficient(bad, atom))

    def test_same_budget_and_only_compatible_new_atoms(self):
        base = set(d25c.atoms(False))
        for c in self.b["cases"]:
            task = c["task"]
            points = d25bmin._prefixes(task, lang.ZERO)
            self.assertEqual(set(c["results"]), set(rules.POLICIES))
            for method, row in c["results"].items():
                added = {tuple(item["atom"]) for item in row["added"]}
                self.assertEqual(len(added), 4)
                self.assertFalse(added & base)
                self.assertLessEqual(row["calls"], d26.LIMIT)
                self.assertEqual(row["calls"], len(row["log"]))
                self.assertTrue(all(d25c._atom(a, x) for a in added for x in points))
                if method == "threshold":
                    self.assertTrue(all(a[1:3] in rules.OLD for a in added))
                if row["winner"]:
                    used = set(map(tuple, row["winner"]["clauses"]))
                    self.assertTrue(used & added)
                    self.assertTrue(used <= base | added)
                self.assertEqual(row["added"], rules.propose(dict(task, name="blind"), method, self.lib))
            # Four gap rules and control differ only in order before extras.
            direct = rules.propose(task, "preimage", [])
            short = rules.propose(task, "learned", self.lib[:4])
            self.assertEqual({tuple(x["atom"]) for x in direct}, {tuple(x["atom"]) for x in short})

    def test_post_run_attribution_without_changing_scores(self):
        visible = set(d25c.atoms(False))
        def offered(row):
            return visible | {tuple(z["atom"]) for z in row["added"]}
        def used(row):
            return set(map(tuple, row["winner"]["clauses"]))
        rows, exposed, origins = [], [], Counter()
        for c in self.b["cases"]:
            features = rules._features(c["task"])
            directions = [rules.direction(features, (i+1, i, -1)) for i in range(2, 10, 2)]
            name = c["task"]["name"]
            if tuple(c["reference"]["clauses"][0][1:3]) not in directions:
                exposed.append(name)
            a, b = c["results"]["learned"], c["results"]["preimage"]
            rows.append((name, a, b))
            for row, method in ((a, "learned"), (b, "preimage")):
                if row["winner"]:
                    origins.update((method, z["source"]) for z in row["added"]
                                   if tuple(z["atom"]) in used(row))
        self.assertEqual(exposed, ["B064"])
        self.assertEqual(sum(offered(a) == offered(b) for _, a, b in rows), 74)
        self.assertEqual([i for i, a, b in rows if not used(b) <= offered(a)], ["B036"])
        self.assertEqual([i for i, a, b in rows if a["winner"] and not used(a) <= offered(b)],
                         ["B036"])
        self.assertEqual([i for i, a, _ in rows if not a["winner"]], ["B007"])
        self.assertEqual(origins["learned", "rule 5"], 2)
        self.assertEqual(origins["learned", "rule 6"], 0)
        self.assertEqual(origins["preimage", "fallback"], 7)

    def test_worked_lean_examples_match_the_replayed_jobs(self):
        cases = {c["task"]["name"]: c for c in self.b["cases"]}
        examples = [("B007", "preimage"), ("B036", "learned"), ("B036", "preimage")]
        jobs = [(cases[n]["task"], {"candidate": cases[n]["results"][m]["winner"]})
                for n, m in examples]
        source = d24lean.render(jobs)[0].replace("<;> omega\n", "<;> (first | omega | grind)\n")
        self.assertEqual((d2.EXAMPLES / "D26Examples.lean").read_text(), source)

    def test_reconstruct_and_refuse_forged_ledgers(self):
        c = next(c for c in self.b["cases"] if c["results"]["learned"]["winner"])
        task, saved = c["task"], c["results"]
        with patch.object(d24check, "_z3", side_effect=AssertionError):
            self.assertEqual(d26.compare(task, self.lib, saved), saved)
        for edit in (lambda r: r.update(winner=None), lambda r: r["log"].append(None),
                     lambda r: r["log"].__setitem__(0, [0, 0, 0, 0, False]),
                     lambda r: r["added"][0].update(source="answer")):
            forged = deepcopy(saved)
            edit(forged["learned"])
            with self.assertRaises(ValueError):
                d26.compare(task, self.lib, forged)
        with patch.object(d24check, "_z3", return_value="sat"):
            with self.assertRaisesRegex(ValueError, "fails preservation"):
                d26.compare(task, self.lib, saved, recheck=True)
        with self.assertRaises(ValueError):
            d26.compare(dict(task, reference=c["reference"]), self.lib)

    def test_no_credit_for_exhaustion(self):
        with patch.object(d26, "LIMIT", 0):
            c = self.a["cases"][0]
            result = d26.compare(c["task"], self.lib)
            self.assertEqual(result["learned"]["status"], "inconclusive")
            self.assertFalse(any(r["winner"] for r in result.values()))
        with self.assertRaises(ValueError):
            d26.evaluate(self.a, replay=False)

    def test_decision_requires_paired_margin_over_every_control(self):
        def sample(i, direct):
            def row(p):
                win = p == "learned" or (p == "preimage" and i < direct)
                return dict(status="proved" if win else "excluded", closed=win, calls=0, log=[])
            return dict(task=dict(name=str(i)), results={p: row(p) for p in rules.POLICIES})
        for direct in (90, 91):
            out = d26.summary([sample(i, direct) for i in range(100)])
            self.assertTrue(out["original_gate"])
            self.assertEqual(out["advance"], direct == 90)
