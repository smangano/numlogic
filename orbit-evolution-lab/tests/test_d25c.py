"""The elimination transcript, subset search and Lean checks have different roles."""
from collections import Counter
from copy import deepcopy
import unittest
from unittest.mock import patch

import d2
from oel import d2journal, d24check, d24lang as lang, d24lean, d25bgen, d25c, weighted_kernel
from oel.__main__ import read


class Houdini(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = read(d2.EXAMPLES / "generated.json")
        cls.report = read(d2.EXAMPLES / "houdini.json")
        cls.tasks = {r["task"]["name"]: r["task"] for r in cls.corpus["cases"] if r["split"] == "test"}
        cls.rows = {r["task"]: r for r in cls.report["cases"]}

    def test_grammar_and_task_boundary(self):
        self.assertEqual([len(set(d25c.atoms(h))) for h in (False, True)], [528, 1650])
        for helper in (False, True):
            self.assertEqual(d25c.atoms(helper).count(d25c.GOAL), 1)
        self.assertEqual(d2journal.digest(self.corpus), d25c.CORPUS)
        self.assertEqual(list(self.tasks), list(self.rows))
        self.assertEqual(len(self.rows), 360)
        # The solver gets no reference, minimum, task size, split or training data.
        t = self.tasks["M1441"]
        self.assertEqual(set(t), {"name", "rows", "start"})
        with self.assertRaises(ValueError):
            d25c.solve(dict(t, size=3))
        with self.assertRaises(ValueError):
            d25c.verify(self.corpus, dict(self.report, cases=[]))
        with self.assertRaises(ValueError):
            d25c.verify(dict(self.corpus, cases=[]), self.report)
        with self.assertRaises(ValueError):
            d25c.verify(self.corpus, None)

    def test_coverage_and_first_closed_set(self):
        self.assertEqual(Counter(r["lower"] for r in self.rows.values()), {1:120, 2:120, 3:120})
        self.assertEqual(d25c.summary(list(self.rows.values())), self.report["summary"])
        self.assertEqual({name for name, r in self.rows.items() if not r["banks"][0]["closed"]},
                         {"M1305", "M1360", "M1425"})
        self.assertEqual(sum(r["winner"]["aux"] == lang.ZERO for r in self.rows.values()), 348)
        self.assertEqual(Counter(len(r["alternative"]["winner"]["clauses"])
                                 for r in self.rows.values() if r["alternative"]), {3:6, 4:3})
        # Claude reported the first closed set, possibly with more than the
        # minimum number of clauses. Compare the actual number of survivors.
        control = d2.HERE.parent / "claude/review/checks/oel-d25b/results-test.txt"
        lines = [line.split() for line in control.read_text().splitlines()]
        self.assertEqual([line[0] for line in lines], list(self.rows))
        for line in lines:
            r = self.rows[line[0]]
            self.assertEqual(line[3], "proved")
            bank = next(b for b in r["banks"] if b["closed"])
            self.assertEqual(bank["surviving"], int(line[-3]))
            self.assertEqual(len(r["winner"]["clauses"]), r["lower"])

    def test_jointly_inductive_atoms(self):
        # Swap L and R starting at (0,0). Neither L>=0 nor R<=0 is
        # sufficient on its own. Together with L<=R they force equality.
        task = dict(name="Swap", start=[0,0,0], rows=[[0,[0,1,0],[1,0,0]]]*4)
        live = [d25c.GOAL, (-1,1,0,0,0,0), (-1,0,-1,0,0,0)]
        checks = d25c._Checks(task, d25c.VISIBLE, [None], False)
        with patch.object(d24check, "_z3", side_effect=AssertionError):
            self.assertIsNone(d25c._reduce(task, d25c.VISIBLE, live, 1, checks)[0])
            winner, _ = d25c._reduce(task, d25c.VISIBLE, live, 2, checks)
        self.assertEqual(winner["clauses"], sorted(map(list, live[1:])))
        self.assertEqual(d24lean.replay([(task, {"candidate": winner})])[1], ["proved"])

    def test_induction_failures_are_not_input_words(self):
        task, row = self.tasks["M1305"], self.rows["M1305"]
        self.assertEqual(row["banks"][0]["steps"][-1], [1,1,2,0,0])
        self.assertFalse(row["banks"][0]["closed"])
        self.assertTrue(row["banks"][-1]["closed"])
        with patch.object(d24check, "_z3", side_effect=AssertionError):
            for name in ("M0002", "M1305", "M1321", "M1360", "M1441"):
                self.assertEqual(d25c.solve(self.tasks[name], self.rows[name]), self.rows[name])
        self.assertEqual(d24lean.replay([(task, {"candidate": row["winner"]})])[1], ["proved"])

    def test_refuse_tampered_bank_without_fresh_solver(self):
        task, row = self.tasks["M1441"], self.rows["M1441"]
        for field, value in (("steps", None), ("steps", []), ("steps", [[0,3,2,0,1]]),
                             ("steps", [[0,1,2,0,True]]), ("tests", None), ("tests", []),
                             ("closed", False), ("live_id", ""), ("surviving", 133)):
            bad = deepcopy(row)
            bad["banks"][0][field] = value
            with self.subTest(field=field), patch.object(d24check, "_z3", side_effect=AssertionError):
                with self.assertRaises(ValueError):
                    d25c.solve(task, bad)
        for key, value in (("banks", [None]), ("winner", lang.BARE), ("lower", 2)):
            with self.assertRaises(ValueError):
                d25c.solve(task, dict(row, **{key:value}))
        with self.assertRaises(ValueError):
            d25c.solve(self.tasks["M1321"], dict(self.rows["M1321"], alternative=None))

    def test_recheck_and_unknown_fail_closed(self):
        task, row = self.tasks["M1441"], self.rows["M1441"]
        with patch.object(d24check, "_z3", return_value="sat"):
            with self.assertRaisesRegex(ValueError, "fails preservation"):
                d25c.solve(task, row, recheck=True)
        with patch.object(d24check, "_z3", side_effect=RuntimeError("unknown")):
            with self.assertRaisesRegex(RuntimeError, "unknown"):
                d25c.solve(task)
        # Malformed SAT models cannot be accepted as eliminations.
        with patch.object(d24check, "_z3", return_value="sat"):
            with self.assertRaisesRegex(ValueError, "assignment"):
                d25c.solve(task)

    def test_separate_four_clause_audit(self):
        task = self.tasks["M1321"]
        extra = self.rows["M1321"]["alternative"]["winner"]
        self.assertEqual(len(extra["clauses"]), 4)
        jobs = [(task, {"candidate": extra})]
        with self.assertRaises(ValueError):
            d24lean.render(jobs)
        with self.assertRaises(ValueError):
            d24check.solver_step(task, extra)
        self.assertIn("theorem result", d25c.replay_visible(jobs))
        for wrong in (self.rows["M1321"]["winner"], dict(extra, clauses=extra["clauses"]*2),
                      dict(extra, clauses=[[-1, 1, 1, 1, 0, 0]]), dict(extra, aux=[False, 0, 0])):
            with self.assertRaises(ValueError):
                d25c._validate_visible(wrong)

    def test_negative_lean_instances_match_the_eliminations(self):
        source = (d2.EXAMPLES / "HoudiniVisible.lean").read_text()
        self.assertIn("def start : Point := (false, 2, 3)", source)
        names = [name for name, row in self.rows.items() if not row["banks"][0]["closed"]]
        for name in names:
            task = self.tasks[name]
            self.assertEqual(task["start"], [0, 2, 3])
            table = d24lean._machine(task).split("def tick : Registers → Bool → Registers\n")[1]
            self.assertIn(f"def tick{name} : Tick\n" + table, source)
            path = self.rows[name]["banks"][0]["steps"]
            trace = ",\n".join(f"    (({d24lean._bit(s)}, {l}, {r}), {d24lean._bit(b)})"
                               for s, l, r, _h, b in path)
            self.assertIn(f"theorem no{name} : ¬proofExists tick{name} := by\n"
                          "  apply obstruction (trace := [\n" + trace + "])\n  decide +kernel", source)
        # Compile the repository theorem in isolation, independently of the
        # untrusted search ledgers and the positive-certificate generator.
        with weighted_kernel._workspace() as (_, compile_module, check):
            compile_module("HoudiniVisible", source.encode())
            check(["HoudiniVisible"])
            targets = ["obstruction", "atom_count"] + ["no"+n for n in names]
            audit = "import HoudiniVisible\n" + "".join(
                f"#print axioms HoudiniVisible.{n}\n" for n in targets)
            lines = compile_module("VisibleAudit", audit.encode()).splitlines()
            self.assertEqual(len(lines), len(targets))
            for n, line in zip(targets, lines):
                self.assertIn(line, (f"'HoudiniVisible.{n}' does not depend on any axioms",
                                     f"'HoudiniVisible.{n}' depends on axioms: [propext, Quot.sound]"))

    def test_supplied_threshold_is_outside_the_search_grammar(self):
        supplied = {"clauses": [[-1,1,0,0,0,1], [-1,1,1,0,0,5]], "aux": [0,0,0]}
        with self.assertRaisesRegex(ValueError, "outside generator grammar"):
            d25bgen.check_reference(supplied, 2)
        names = ("M1305", "M1360", "M1425")
        jobs = [(self.tasks[name], {"candidate": supplied}) for name in names]
        source, statuses = d24lean.replay(jobs)
        self.assertEqual(statuses, ["proved"]*3)
        self.assertEqual((d2.EXAMPLES / "HoudiniThreshold.lean").read_text().split("\n", 1)[1],
                         source)
