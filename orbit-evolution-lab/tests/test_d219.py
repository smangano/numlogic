"""Proof obligations must be reproved, including when a saved report says closed."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d216, d216gate, d217lang, d217lean, d219, d219controls
from oel import d219cut, d219deletions, d219goals, weighted_kernel
from oel.d216controls import rows

LAB = Path(__file__).resolve().parents[1]
REPORT = LAB / "examples/d2/d219.json"
TASK = dict(rows=rows(7998), goal="cycles")
CLOCK = dict(goal="clock")


def conditional(claim="target"):
    return dict(kind="proof", defs=[], lemmas=[], assuming=claim,
                proof=[["intro", "h"], ["exact", "h"]])


def leaves(p, task=CLOCK):
    d217lang.compile_proof(p, scanner=task != CLOCK, credit=True)
    return d219goals.obligations(task, p, None)


def answer(row, *steps):
    return dict(id=row["id"], proposal=dict(kind="proof", defs=[], lemmas=[], proof=list(steps)))


class Obligations(unittest.TestCase):
    def test_paths_and_scope(self):
        p = conditional("And(True,True) & ((True|False)&allN(lambda x: (x==x)&True))")
        records = leaves(p)
        self.assertEqual([r["path"] for r in records], ["LL", "LR", "RL", "RR"])
        self.assertEqual(len({r["id"] for r in records}), 4)
        self.assertEqual(records[2]["claim"], "True|False")
        self.assertIn("allN", records[3]["claim"])
        self.assertEqual(records, leaves(deepcopy(p)))
        self.assertEqual(len(leaves(conditional("implies(True,True&False)"))), 1)
        self.assertEqual(d219goals._tree({"LL": "a", "LR": "b", "R": "c"}), "⟨⟨a, b⟩, c⟩")

    def test_binding_and_untrusted_reports(self):
        p, _ = d219controls.half()
        one, two = leaves(p, TASK)
        reply = answer(one, ["omega"])
        changed = deepcopy(p)
        changed["defs"][0]["value"] = "x"
        for altered in (leaves(changed, TASK), leaves(p, dict(TASK, rows=rows(315))),
                        d219goals.obligations(TASK, p, {"different": "evidence"})):
            with self.assertRaises(ValueError):
                d219goals.match_answers(altered, [reply])
        for answers in ([one], [reply, reply], [dict(reply, status="closed")], [dict(reply, id=[])],
                        [dict(reply, proposal="x"*131072)], {}, None):
            with self.subTest(answers=type(answers)), self.assertRaises(ValueError):
                d219goals.match_answers([one, two], answers)
        self.assertEqual(d219goals.match_answers([one, two], [reply]), {one["id"]: reply["proposal"]})

    def test_proof_state_requires_fresh_answers(self):
        p = conditional()
        with self.assertRaisesRegex(ValueError, "list of answers"):
            d219.submit(CLOCK, p, None)
        records = leaves(p)
        records[0].update(status="closed", attempt="proved", answer_sha256="old")
        with patch.object(d219goals, "_targets"), patch.object(d219goals, "shortcut", return_value="direct"), \
                patch.object(d219goals, "_complete", side_effect=AssertionError):
            result = d219goals.check(CLOCK, p, records, [], self.fail, self.fail)
        self.assertEqual(result, ("direct", False))
        self.assertEqual(records, leaves(p))

    def test_timeout_is_not_a_broken_proof(self):
        def timeout(*_):
            raise RuntimeError("failed to run lean") from subprocess.TimeoutExpired("lean", 120)

        with self.assertRaises(d216gate.ResourceLimit):
            try:
                timeout()
            except RuntimeError as exc:
                d217lean._diagnose(exc, {})
        self.assertEqual(d219goals.shortcut(leaves(conditional()), timeout, self.fail), "resource")

    def test_open_partial_failed_and_completed(self):
        p, proofs = d219controls.half()
        with weighted_kernel._workspace() as (_, comp, replay):
            d217lean.prepare(TASK, None, None, comp, replay, credit=True)
            trace = d217lang.compile_proof(p, scanner=True, credit=True)
            d217lean.replay_program(trace, comp, replay, supported=False, conditional=True, credit=True)

            def attempt(answers):
                # Each run starts with untrusted inputs only. Closure is never
                # imported from a previous run, even inside the same folder.
                records = leaves(p, TASK)
                status = d219goals.check(TASK, p, records, answers, comp, replay)
                return status, records

            first, second = leaves(p, TASK)
            a, b = [dict(id=r["id"], proposal=pf) for r, pf in zip([first, second], proofs)]
            status, records = attempt([b])
            self.assertEqual(status, ("miss", False))
            self.assertEqual([r["status"] for r in records], ["open", "closed"])
            status, records = attempt([dict(a, proposal=b["proposal"]), b])
            self.assertEqual(status, ("miss", False))
            self.assertEqual(records[0]["attempt"], "rejected")
            self.assertEqual(records[0]["status"], "open")
            status, records = attempt([b, a])
            self.assertEqual(status, ("miss", True))
            self.assertEqual([r["status"] for r in records], ["closed", "closed"])

    def test_no_parent_backdoor_or_new_assumption(self):
        p = conditional()
        for proof in (p, dict(p, using={}), answer(leaves(p)[0], ["exact", "Proposal.accepted"])["proposal"],
                      answer(leaves(p)[0], ["exact", "pending"])["proposal"],
                      answer(leaves(p)[0], ["exact", "Proposal.due0"])["proposal"],
                      answer(leaves(p)[0], ["exact", "Answer1.accepted"])["proposal"]):
            with self.assertRaises(ValueError):
                d219goals._answer(0, CLOCK, p, proof, self.fail, self.fail)

    def test_resources_do_not_grant_credit_and_tool_errors_propagate(self):
        p = conditional()
        for failure, expected in ((d216gate.ResourceLimit("limit"), "resource"),
                                  (ValueError("ill-typed"), "rejected"),
                                  (RuntimeError("broken compiler"), None)):
            with patch.object(d219goals, "_targets"), patch.object(d219goals, "shortcut", return_value="direct"), \
                    patch.object(d219goals, "_answer", side_effect=failure), \
                    patch.object(d219goals, "_complete", side_effect=AssertionError):
                records = leaves(p)
                args = CLOCK, p, records, [answer(records[0], ["omega"])], self.fail, self.fail
                if expected is None:
                    with self.assertRaises(RuntimeError):
                        d219goals.check(*args)
                else:
                    self.assertEqual(d219goals.check(*args), ("direct", False))
                    self.assertEqual((records[0]["attempt"], records[0]["status"]), (expected, "open"))
        with self.assertRaisesRegex(RuntimeError, "broken compiler"):
            d219goals.shortcut(leaves(p), lambda *_: (_ for _ in ()).throw(RuntimeError("broken compiler")),
                               self.fail)

    def test_direct_projection_below_a_conjunction(self):
        p = conditional("True & (target & True)")
        p["proof"][-1] = ["exact", "And.left(And.right(h))"]
        r = d219.submit(CLOCK, p)
        self.assertEqual((r["status"], r["coverage"], r["shortcut"]), ("partial", False, "direct"))
        self.assertEqual(len(r["obligations"]), 3)

    def test_failure_does_not_open_unchecked_claims(self):
        p = conditional("False")
        result = d219.submit(CLOCK, p)
        self.assertEqual(result["status"], "rejected")
        self.assertFalse(result["coverage"])
        self.assertEqual(result["obligations"], [])
        self.assertEqual(result["deletions"], [])

    def test_cut_failure_classes(self):
        _, _, task, p, _ = list(d219controls.examples())[1]
        for exc, expected in ((d216gate.ResourceLimit("limit"), "resource"),
                              (ValueError("bad step"), "breaks"), (RuntimeError("replay"), None)):
            with patch.object(d217lean, "replay_program", side_effect=exc):
                if expected is None:
                    with self.assertRaises(RuntimeError):
                        d219deletions.replay_deletions(task, p, self.fail, self.fail)
                else:
                    trial, = d219deletions.replay_deletions(task, p, self.fail, self.fail)
                    self.assertEqual(trial["status"], expected)
        p["assuming"] = "discovery(0)==discovery(0)"
        trial, = d219deletions.replay_deletions(task, p, self.fail, self.fail)
        self.assertEqual(trial["status"], "blocked")


class Archive(unittest.TestCase):
    def test_saved_results(self):
        report = json.loads(REPORT.read_bytes())
        self.assertEqual(report["format"], "oel.d219.obligations.v1")
        examples = list(d219controls.examples())
        self.assertEqual(len(report["cases"]), len(examples))
        data = {}
        for c, (key, label, task, p, replies) in zip(report["cases"], examples):
            self.assertEqual([c[k] for k in ("id", "label", "task", "proposal")], [key, label, task, p])
            self.assertEqual([a["proposal"] for a in c["answers"]], replies)
            if key == "half":
                for file, value in (("task", task), ("parent", p), ("first", c["answers"][:1]),
                                    ("both", c["answers"])):
                    path = REPORT.parent / "d219-inputs" / (file+".json")
                    self.assertEqual(json.loads(path.read_bytes()), value)
            data[key] = r = c["result"]
            self.assertEqual(sha256(d216._encode(p)).hexdigest(), r["proposal_sha256"])
            self.assertEqual(sha256(d217lean.target(task).encode()).hexdigest(), r["target_sha256"])
            self.assertEqual([o["id"] for o in r["obligations"]],
                             [o["id"] for o in d219goals.obligations(task, p, r["args"])])
            self.assertEqual([d["name"] for d in r["deletions"]], [d["name"] for d in p["lemmas"]])
            for trial in r["deletions"]:
                edited, n = d219cut.cut(p, trial["name"])
                self.assertEqual(n, trial["removed"])
                self.assertEqual(sha256(d216._encode(edited)).hexdigest(), trial["sha256"])
        for key in ("idle", "assume"):
            self.assertIn("discovery", data[key]["audit"]["dependencies"])
            self.assertEqual(data[key]["deletions"][-1]["status"], "survives")
        self.assertFalse(data["assume"]["coverage"])
        self.assertEqual(data["void"]["shortcut"], "contradiction")
        for key in ("phase", "width"):
            self.assertEqual([row["status"] for row in data[key]["deletions"]], ["breaks"]*74)
            self.assertEqual([row["status"] for row in data[key]["obligations"]], ["open"]*2)
            self.assertFalse(data[key]["coverage"])
        self.assertNotEqual(data["phase"]["obligations"][1]["id"], data["width"]["obligations"][1]["id"])
        self.assertEqual([r["status"] for r in data["half"]["obligations"]], ["closed"]*2)
        self.assertTrue(data["half"]["coverage"])
        self.assertEqual(data["half"]["status"], "partial")

    def test_cli_requires_original_inputs(self):
        cli = [sys.executable, "-B", "-S", str(LAB/"d2.py"), "obligations"]
        cmd = subprocess.run([*cli, "--answers", "unused"], text=True, capture_output=True, timeout=20)
        self.assertIn("--answers requires", cmd.stderr)

    def test_comparison_rejects_changed_evidence(self):
        with TemporaryDirectory() as directory, patch.object(d219, "controls", return_value=json.loads(REPORT.read_bytes())):
            path = Path(directory) / "out"
            d219.run(write=path)
            self.assertEqual(path.read_bytes(), REPORT.read_bytes())
            with self.assertRaises(FileExistsError):
                d219.run(write=path)
            path.write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError, "differs"):
                d219.run(check=path)
