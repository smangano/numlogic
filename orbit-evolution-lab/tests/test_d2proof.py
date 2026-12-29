"""End-to-end D2.2 regression, submitted evidence and scope of failures."""

import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

import d2
from oel import d2lang, d2lean, d2proof, d2screen, scanner


def example(name):
    return json.loads((d2.EXAMPLES / (name + ".json")).read_text())


class Countdown(unittest.TestCase):
    def test_rebuild_every_snapshot_with_lean(self):
        files = d2.regression()
        for name, data in files.items():
            self.assertEqual((d2.EXAMPLES / name).read_bytes(), data.encode())
        report = json.loads(files["report.json"])
        cases = report["cases"]
        self.assertEqual([(c["attempts"], c["boundary"], c["survivors"]) for c in cases],
                         [(792, 36, 2)] + [(792, 36, 0)]*3)
        self.assertEqual([c["failed"] for c in cases], [None, "balance", "finish", "finish"])
        self.assertEqual([c["potential"] for c in cases],
                         [[0,1,1,2,2], [], [0,1,0,1,1], [0,1,1,2,2]])
        for c in cases[1:]:
            self.assertEqual(c["witness"], {"seed": 1, "orbit": [1,1]})
        self.assertEqual(files["Proof.lean"].splitlines()[0], "import OELCountdown")
        self.assertNotIn("CountdownFive", files["Proof.lean"])

    def test_recover_both_orders_and_check_against_archived_semantics(self):
        original = example("claim")
        hits = d2screen.screen(original["rows"])["hits"]
        self.assertEqual([h["op"] for h in hits], ["le", "le"])
        self.assertEqual(hits[0]["program"], original["program"])
        for _, _, rows in d2.fixtures():
            for x in list(range(256)) + [2**101, 2**101-1]:
                self.assertEqual(d2proof.tick(rows, 0, x), scanner.tick(rows, x))
        self.assertEqual(d2proof.orbit(original["rows"], 0, 7), [7,6,8,0])
        self.assertEqual(d2proof.orbit(original["rows"], 0, 0), [0])
        for hit in hits:
            self.assertEqual(d2proof.propose(dict(original, program=hit["program"]))["kind"],
                             "additive")

    def test_nonzero_initial_state_and_no_dependency_on_producer(self):
        c = example("claim")
        # Rotate states, including the initial state. Swap the addition order.
        c["rows"] = [[(q+1)%5, e] for q,e in c["rows"][-2:] + c["rows"][:-2]]
        c["start"] = 1
        c["program"] = d2screen.screen(c["rows"], 1)["hits"][1]["program"]
        p = d2proof.propose(c)
        self.assertEqual(p["potential"], [2,0,1,1,2])
        with patch.object(d2proof, "derive", side_effect=AssertionError), \
                patch.object(d2proof, "orbit", side_effect=AssertionError):
            self.assertEqual(d2lean.replay([(c, p)])[1], ["proved"])

    def test_unsupported_measures_and_unreachable_states_are_open(self):
        c = example("claim")
        for body in (["length", ["input"]], ["int", 42]):
            c["program"]["body"] = body
            p = d2proof.propose(c)
            self.assertEqual((p["kind"], p["failed"]), ("open", "expression"))
            with self.assertRaises(ValueError):
                d2lean.replay([(c, p)])
        c = example("claim")
        c["rows"] += [[5,0],[5,1]]
        self.assertEqual(d2proof.propose(c)["failed"], "coverage")

    def test_evidence_binding_and_input_validation(self):
        c, p = example("claim"), example("evidence")
        detached = d2proof.propose(c)
        detached["claim"]["start"] = 1
        self.assertEqual(c["start"], 0)
        for bad in (detached, dict(p, potential=[False,1,1,2,2]),
                    dict(p, potential=[1]), dict(p, source="trust me"),
                    dict(p, claim=dict(c, start=False)), dict(p, format="other")):
            with self.assertRaises(ValueError):
                d2proof.submission(c, bad)
        for rows in ([], [[0,1],[0,1]], [[2,0],[0,0]], [[0,False],[0,1]], c["rows"][:-1]):
            with self.assertRaises(ValueError):
                d2proof.propose(dict(c, rows=rows))

    def test_lean_rejects_corrupt_evidence_even_when_rebound(self):
        c, p = example("claim"), example("evidence")
        # Packet structure is valid. The theorem itself must fail in Lean.
        reset = dict(c, rows=list(d2.fixtures())[-1][2])
        for claim, packet in [
            (c, dict(p, potential=[0,1,1,2,1])),
            (reset, dict(p, claim=reset)),
            (reset, dict(d2proof.propose(reset), seed=0)),
        ]:
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                d2lean.replay([(claim, packet)])


class WordLaws(unittest.TestCase):
    def test_paired_induction_and_real_counterexamples(self):
        requests = []
        for op in ("le", "lt", "eq"):
            c = example("law")
            c["law"]["body"][0] = op
            p = d2proof.propose(c)
            requests.append((c, p))
            if op != "le":
                self.assertFalse(d2lang.evaluate(c["law"], p["word"]))
        self.assertEqual(requests[1][1]["word"], [])
        self.assertEqual(requests[2][1]["word"], [False])
        c = example("law")
        c["law"]["defs"][1]["body"] = ["int", -11]
        requests.append((c, d2proof.propose(c)))
        self.assertEqual(requests[-1][1]["kind"], "open")
        # The two sides now have identical constant updates.
        c["law"]["defs"][2]["body"] = ["int", -11]
        requests[-1] = c, d2proof.propose(c)
        self.assertEqual(d2lean.replay(requests)[1], ["proved", "refuted", "refuted", "proved"])

    def test_true_but_not_inductive_and_nonlinear(self):
        # From zero, doubling and tripling both stay at zero. Equality fails
        # on a hypothetical pair (1,1), so the submitted invariant is too weak.
        c = example("law")
        c["law"]["body"][0] = "eq"
        for k, fn in enumerate(c["law"]["defs"][1:], 2):
            fn["body"] = ["mul", ["int", k], ["var", "u"]]
        self.assertEqual(d2proof.propose(c)["failed"], "closure")
        fn["body"] = ["mul", ["var", "u"], ["var", "u"]]
        self.assertEqual(d2proof.propose(c)["failed"], "expression")

    def test_cli_explicit_padding_and_duplicate_keys(self):
        cmd = [sys.executable, "-B", str(Path(d2.__file__)), "eval", "--word"]
        run = subprocess.run(cmd + [str(d2.EXAMPLES/"law.json"), "00"], check=True,
                             capture_output=True, text=True)
        self.assertEqual(len(json.loads(run.stdout)["trace"]), 4)
        run = subprocess.run(cmd + ["/dev/stdin", "0"], input='{"defs":[],"defs":[]}',
                             capture_output=True, text=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("duplicate JSON key", run.stderr)
