"""D2.17 proof boundary, generic language and transfer regression tests."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d216, d216gate, d217, d217controls, d217lang, d217lean, scanner


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "examples/d2/d217"
INPUTS = ROOT / "examples/d2/d217-inputs"
CLOCK = dict(goal="clock")


def load():
    return json.loads((ARCHIVE / "report.json").read_bytes())


def proof(*steps):
    return dict(kind="proof", defs=[], lemmas=[], proof=list(steps))


class Language(unittest.TestCase):
    def test_reject_untrusted_text_and_unknown_references_before_lean(self):
        expressions = ["", "x\n#eval 123", "by omega", "Lean.reduceBool", "sorryAx",
                       "__import__('sys')", "D216.valid", "D216.Target", "D217.checked",
                       "Proposal.accepted", "phase", "tick", "cost", "Nat.add_assoc.foo",
                       "Nat.div(a=3)", "Nat.__class__", "1<2<3", "Nat <=> Nat",
                       "Nat # ignored", "x; rfl", "4.2", "1/2", "-1", str(2**64),
                       "allN(lambda x=0: True)", "funN(lambda x,y: x+y)", 1, None]
        with patch.object(d217lean, "verify", side_effect=AssertionError):
            for expr in expressions:
                with self.subTest(expr=expr):
                    self.assertEqual(d217._check(CLOCK, proof(["exact", expr]))["status"], "rejected")
            for step in (["admit"], ["run_tac", 0], ["native_decide"], ["rw"], ["exact"],
                         ["intro", "a", "a"], ["have", "target", "True"], ["intro", "Nat"],
                         ["exact", "true", "import Std"], ["unfold", "a\nend"], [], None):
                self.assertEqual(d217._check(CLOCK, proof(step))["status"], "rejected")

    def test_whitelist_bindings_and_conditional_support(self):
        steps = proof(["have", "fact", "True", [["exact", "trivial"]]],
                      ["have", "eq", "allN(lambda x: x==x)", [["intro", "x"], ["rfl"]]],
                      ["exact", "fact"])
        self.assertIn("u_fact : True", d217lang.compile_proof(steps, scanner=False)[0]["lines"][0])
        for p in (dict(steps, source=""), dict(steps, trace=[]), dict(steps, using={}),
                  proof(["exact", "cost(0)"]), proof(["intro", "x"], ["intro", "x"]),
                  proof(["cases", "q", "True", [["intro", "i"]], [["exact", "i"]]]),
                  proof(["have", "a", "False", [["exact", "a"]]])):
            with self.assertRaises(ValueError):
                d217lang.compile_proof(p, scanner=False)
        with self.assertRaisesRegex(ValueError, "unknown name"):
            d217lang.compile_proof(proof(["exact", "dropCost(0)"]), scanner=True)

    def test_scope_is_acyclic_and_bounded(self):
        original = d217controls.clock()
        for name in ("accepted", "phase", "_", "Nat", "n.m", "h ", "abc\n#eval", [], None):
            p = deepcopy(original)
            p["lemmas"][1]["name"] = name
            with self.assertRaises(ValueError):
                d217lang.compile_proof(p, scanner=False)
        for bad in (dict(original, defs=original["defs"]*25),
                    proof(*([["omega"]]*97)), proof(["exact", "1+"*40+"1"]),
                    proof(["exact", "Nat"*25000])):
            with self.assertRaises(ValueError):
                d217lang.compile_proof(bad, scanner=False)
        for bad in ("reading(p,s,j)", "phase(p)", "cost(j)"):
            original["defs"][0]["value"] = bad
            with self.assertRaisesRegex(ValueError, "unknown name"):
                d217lang.compile_proof(original, scanner=False)

    def test_no_goal_or_proof_templates_in_shared_language(self):
        for p, name in ((d217controls.clock(), "phase"), (d217controls.half(), "cap"),
                        (d217controls.escape(), "growth")):
            self.assertNotIn(name, d217lang.FACTS | d217lang.SCANNER)
            trace = d217lang.compile_proof(p, scanner=name != "phase")
            self.assertEqual(trace[-1]["statement"], "theorem accepted : D216.Target := by")
            self.assertTrue(any(name in d["uses"] for d in trace))
        self.assertNotIn("Increases", d217lang.SCANNER)
        self.assertNotIn("NoRepeat", d217lean.CLOCK)
        self.assertNotIn("phase", d217lean.CLOCK)

    def test_removing_the_solver_conclusion_leaves_only_local_facts(self):
        data = {c["id"]: c for c in load()["cases"]}
        c = data["bridge"]
        lib = d217lean._support().decode()
        self.assertIn("theorem Valid.nonincrease", lib)
        self.assertNotIn("theorem Valid.cycles", lib)
        self.assertNotIn("theorem Valid.width_bound", lib)
        facts = d217lean.facts(c["task"]["rows"], c["result"]["args"])
        self.assertIn("theorem dropCost", facts)
        self.assertIn("theorem fitsCost", facts)
        self.assertNotIn("theorem cycles", facts)
        self.assertNotIn("repeat_of_bounded", facts)
        self.assertEqual(data["sketch"]["result"]["args"], c["result"]["args"])
        self.assertEqual(data["stride"]["result"]["args"], c["result"]["args"])
        self.assertEqual(data["stride"]["result"]["status"], "rejected")
        self.assertIn("drop, proof line", data["stride"]["result"]["reason"])
        cap = lambda k: next(d for d in data[k]["result"]["trace"] if d["name"] == "cap")
        self.assertEqual(cap("half"), cap("bridge"))
        # A real first-step counterexample to the shortcut, independently of
        # omega's incomplete proof or any model in the Lean diagnostic.
        args = c["result"]["args"]
        def price(x):
            p = q = 0
            while x:
                i = 2*q + x%2
                p += args["pay"][i]
                q = args["next"][i]
                x //= 2
            return p + args["end"][q]
        seeds = scanner.orbit(scanner.table(c["task"]["rows"]), 1, 3)
        self.assertEqual(seeds, [1, 2, 3, 2])
        self.assertEqual([price(x) for x in seeds], [2, 4, 2, 4])


class Gate(unittest.TestCase):
    def test_parser_warnings_cannot_abort_the_worker(self):
        malformed = d217.submit(CLOCK, proof(["exact", "1and 2"]))
        self.assertEqual(malformed["status"], "rejected")

    def test_an_unlabelled_table_can_ask_for_a_side_without_overriding_a_label(self):
        task = dict(rows=d217controls.rows(315))
        plan = dict(kind="price", reader="bit", gap=1)
        packet = dict(side="cycles", submission=plan)
        response = d217.submit(task, packet)
        self.assertEqual(response["side"], "cycles")
        self.assertEqual(response["status"], "miss")
        self.assertEqual(response["proposal_sha256"], sha256(d216._encode(packet)).hexdigest())
        self.assertEqual(response["target_sha256"],
                         d217.submit(dict(task, goal="cycles"), plan)["target_sha256"])
        self.assertEqual(d217.submit(dict(task, goal="escape"), packet)["status"], "rejected")
        for bad in (plan, dict(packet, side="either"), dict(packet, side="clock"),
                    dict(packet, rows=task["rows"])):
            with self.assertRaises(ValueError):
                d217.submit(task, bad)

    def test_checked_intermediate_facts_do_not_prove_a_global_claim_alone(self):
        # Both applications typecheck in the given context, then fail at the final step.
        for code, plan, use in (
            (40338, dict(kind="lock", width=2, period=2), "locked(1,auto)"),
            (7998, dict(kind="window", gap=4), "windowBound(0,0,auto)"),
        ):
            p = dict(proof(["have", "fact", use], ["exact", "fact"]), using=plan)
            result = d217._check(dict(rows=d217controls.rows(code), goal="cycles"), p)
            self.assertEqual(result["status"], "rejected")
            self.assertIn("accepted, proof line 2", result["reason"])

    def test_local_controls_and_trace_binding(self):
        archive = json.loads((ARCHIVE.parent/"d217-local.json").read_bytes())
        self.assertEqual(archive["format"], "oel.d217.local.v1")
        self.assertEqual([c["result"]["status"] for c in archive["cases"]],
                         ["proved", "miss", "partial", "partial"])
        for c in archive["cases"]:
            fit = d217._fit(c["task"], c["proposal"])
            self.assertEqual(fit["args"], c["result"]["args"])
            self.assertEqual(fit["trace"], c["result"]["trace"])
        from oel import d217window
        c = archive["cases"][0]
        wrong = dict(status="candidate", args=dict(gap=2))
        with patch.object(d217window, "search", return_value=wrong):
            with self.assertRaisesRegex(RuntimeError, "another search"):
                d217._check(c["task"], c["proposal"])
        with patch.object(d217window, "search", side_effect=d216gate.ResourceLimit("stacks")):
            self.assertEqual(d217._check(c["task"], c["proposal"])["status"], "resource")

    def test_wrong_or_out_of_scope_task(self):
        valid = dict(goal="cycles", rows=d217controls.rows(7998))
        for task in (dict(CLOCK, rows=[]), dict(CLOCK, target="True"), dict(valid, goal="either"),
                     dict(valid, rows=[[0, 1]]*6), dict(valid, code=7998)):
            with self.assertRaises(ValueError):
                d217._check(task, proof(["rfl"]))
        plan = dict(kind="sketch", reader=[None, None], gap=1, limit=1)
        with patch.object(d217.d217sketch, "search", side_effect=AssertionError):
            for table in (0, d216.SUCCESSOR):
                t = dict(valid, rows=d217controls.rows(table))
                self.assertEqual(d217._check(t, plan)["status"], "unsupported")
            self.assertEqual(d217._check(CLOCK, plan)["status"], "unsupported")
            self.assertEqual(d217._check(valid, dict(plan, gap=False))["status"], "rejected")
            self.assertEqual(d217._check(valid, dict(kind="lean", body=""))["status"], "unsupported")
            self.assertEqual(d217._check(valid, dict(kind="price", reader="bit", gap=1, goal="escape"))
                             ["status"], "rejected")

    def test_fixed_clock_goal_and_typed_error(self):
        # The proof references a new lemma that was never in the controls.
        clock = d217controls.clock()
        clock["lemmas"].append(d217controls.lemma("identity", [["x", "Nat"]],
                                                   "x+0==x", [["rfl"]]))
        clock["proof"].insert(1, ["have", "used", "identity(n)"])
        self.assertEqual(d217._check(CLOCK, clock)["status"], "proved")
        bad = proof(["intro", "PANIC"], ["exact", "PANIC"])
        result = d217._check(CLOCK, bad)
        self.assertEqual(result["status"], "rejected")
        self.assertIn("accepted, proof line 2", result["reason"])
        self.assertIn("u_PANIC", result["reason"])

    def test_replay_and_resource_failures_are_distinct(self):
        failure = RuntimeError("toolchain missing")
        with patch.object(d217lean, "verify", side_effect=failure):
            with self.assertRaisesRegex(RuntimeError, "toolchain"):
                d217._check(CLOCK, proof(["omega"]))
        for err in ("not found", "D217Proof.lean:1:0: error: unknown module",
                    "D217Proof.lean:5:1: error: internal exception"):
            with self.assertRaises(RuntimeError):
                d217lean._diagnose(RuntimeError(err), {5: ("a", 1)})
        with self.assertRaises(d216gate.ResourceLimit):
            d217lean._diagnose(RuntimeError("D217Proof.lean:5:1: error: deterministic timeout"),
                                {5: ("a", 1)})
        with patch.object(d216, "_LIMIT_SECONDS", 0):
            self.assertEqual(d217.submit(CLOCK, proof(["rfl"]))["status"], "resource")
        with patch.object(d217lean, "verify", side_effect=d216gate.ResourceLimit("heartbeats")):
            self.assertEqual(d217._check(CLOCK, proof(["rfl"]))["status"], "resource")
        self.assertEqual(d217.submit(CLOCK, proof(["untrusted"]))["status"], "rejected")

    def test_archive_and_inputs(self):
        archive = load()
        samples = list(d217controls.examples())
        self.assertEqual(len(archive["cases"]), len(samples))
        for c, (key, label, task, proposal, expected) in zip(archive["cases"], samples):
            self.assertEqual([c[k] for k in ("id", "label", "task", "proposal")],
                             [key, label, task, proposal])
            result = c["result"]
            self.assertEqual(result["status"], expected)
            self.assertEqual(result["target_sha256"], sha256(d217lean.target(task).encode()).hexdigest())
            self.assertEqual(result["proposal_sha256"], sha256(d216._encode(proposal)).hexdigest())
            self.assertEqual(json.loads((INPUTS / f"{key}.json").read_bytes()), proposal)
            if "rows" in task:
                code = d217lean.d216lean.number(task["rows"])
                filename = str(code) + ("-cycles" if code == 21566 and task["goal"] == "cycles" else "")
            else:
                filename = "clock-task"
            self.assertEqual(json.loads((INPUTS / f"{filename}.json").read_bytes()), task)
        with TemporaryDirectory() as root, patch.object(d217, "controls", return_value=archive):
            folder = Path(root) / "copy"
            d217.run(write=folder)
            d217.run(check=folder)
            with self.assertRaises(FileExistsError):
                d217.run(write=folder)
            (folder / "report.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "differs"):
                d217.run(check=folder)

    def test_cli_reports_missing_premise(self):
        cmd = [sys.executable, "-B", "-S", str(ROOT/"d2.py"), "proofs",
               "--task", INPUTS/"clock-task.json"]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        self.assertIn("supply --task", proc.stderr)
        proc = subprocess.run([*cmd, "--proposal", INPUTS/"missing.json"],
                              capture_output=True, text=True, timeout=30)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("unknown name 'cancel'", json.loads(proc.stdout)["reason"])
