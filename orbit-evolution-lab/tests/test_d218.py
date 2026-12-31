"""Keep evidence of use, conditional derivations and coverage distinct."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d216, d217, d217lang, d217lean, d218, d218phase, d218replay
from oel.d216controls import rows

LAB = Path(__file__).resolve().parents[1]
REPORT = LAB / "examples/d2/d218.json"
CLOCK = {"goal": "clock"}
PHASE = dict(rows=rows(40338), goal="cycles")


def sample(**extra):
    return dict(kind="proof", defs=[], lemmas=[], proof=[["exact", "trivial"]], **extra)


class Credit(unittest.TestCase):
    def test_public_archive_and_types(self):
        report = json.loads(REPORT.read_bytes())
        self.assertEqual(report["format"], "oel.d218.credit.v1")
        expected = list(d218.examples())
        self.assertEqual(len(report["cases"]), len(expected))
        for c, (key, label, task, proposal, verdict) in zip(report["cases"], expected):
            self.assertEqual([c[k] for k in ("id", "label", "task", "proposal")],
                             [key, label, task, proposal])
            result = c["result"]
            self.assertEqual(result["status"], verdict)
            self.assertEqual(result["target_sha256"], sha256(d217lean.target(task).encode()).hexdigest())
            self.assertEqual(result["proposal_sha256"], sha256(d216._encode(proposal)).hexdigest())
            trace = d217lang.compile_proof(proposal, scanner=task != CLOCK, credit=True)
            self.assertEqual(result["trace"], trace)
        data = {c["id"]: c["result"]["audit"] for c in report["cases"]}
        self.assertEqual(data["bridge"], data["unused"])
        self.assertEqual(data["bridge"]["plan"], "proved")
        self.assertNotIn("discovery", data["unused"]["dependencies"])
        self.assertIn("drop", data["bridge"]["dependencies"])
        self.assertEqual(data["clock"]["replacements"]["weaken"], "proved")
        self.assertEqual(data["phase"]["plan"], "none")
        self.assertEqual(len(data["phase"]["replacements"]), 74)
        self.assertTrue({"entry", "heads", "HW", "DW", "DV", "close", "allFour"}
                        <= set(data["phase"]["dependencies"]))
        self.assertIn(sha256(REPORT.read_bytes()).hexdigest(), (LAB / "wolfram/D218Credit.wl").read_text())

    def test_no_trusted_solution_or_made_up_lemma(self):
        p = d218phase.program()
        trace = d217lang.compile_proof(p, scanner=True, credit=True)
        source, _ = d217lean.render(trace, credit=True)
        self.assertEqual([line for line in source.splitlines() if line.startswith("import ")],
                         ["import D216Task", "import D218Fold"])
        self.assertNotIn("40338", source)
        self.assertFalse(any(name.endswith(("Termination", "Classification")) for name in d218replay.LIBRARY))
        with self.assertRaises(ValueError):
            d217lang.compile_proof(p, scanner=True)
        for expr in ("correspondence", "Proposal.pending", "SmallMachine40338.first_event",
                     "D218.fold", "fold(lambda x: x,0,1)", "False.evil", "True.elim"):
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                d217lang.compile_proof(sample(assuming=expr), scanner=True, credit=True)

    def test_no_shortcut_from_a_premise(self):
        # Even a circular request, or an impossible assumption, can only
        # prove an implication. Both have zero unconditional coverage.
        for claim, body in (("target", "hyp"), ("False", "False.elim(hyp)")):
            p = sample(assuming=claim)
            p["proof"] = [["intro", "hyp"], ["exact", body]]
            response = d218.submit(CLOCK, p)
            self.assertEqual(response["status"], "partial")
            self.assertIn("pending → D216.Target", response["trace"][-1]["statement"])
            self.assertEqual(response["audit"]["dependencies"], [])
            self.assertEqual(d217._check(CLOCK, p)["status"], "rejected")
        p = d218phase.program()
        del p["assuming"]
        result = d218.submit(PHASE, p)
        self.assertEqual(result["status"], "rejected")
        self.assertNotIn("audit", result)

    def test_break_one_of_the_measures(self):
        p = d218phase.program()
        next(d for d in p["defs"] if d["name"] == "dRead")["value"] = "k*b+tail(1-k*b)"
        result = d218.submit(PHASE, p)
        self.assertEqual(result["status"], "rejected")
        self.assertIn("d10", result["reason"])
        self.assertNotIn("audit", result)

    def test_no_override_of_limits_or_reference_names(self):
        p = sample()
        p["defs"] = [dict(name="a"+str(i), params=[], type="Nat", value="1") for i in range(30)]
        d217lang.compile_proof(p, scanner=True, credit=True)
        with self.assertRaises(ValueError):
            d217lang.compile_proof(p, scanner=True)
        p["defs"][0]["name"] = "pending"
        with self.assertRaisesRegex(ValueError, "reserved"):
            d217lang.compile_proof(p, scanner=True, credit=True)
        p["defs"][0]["name"] = "a0"
        for d in p["defs"]:
            d["value"] = "+".join(["(1+2+3+4+5+6+7+8+9+10)"]*10)
        with self.assertRaisesRegex(ValueError, "structural budget"):
            d217lang.compile_proof(p, scanner=True, credit=True)
        for op in (["obtain", ["x", "x"], "True"], ["obtain", ["x"], "True"],
                   ["split", "True", "x", [["intro", "y"]], [["exact", "y"]]]):
            p = sample()
            p["proof"] = [op]
            with self.assertRaises(ValueError):
                d217lang.compile_proof(p, scanner=True, credit=True)

    def test_plan_mismatch_and_failed_control(self):
        _, _, task, p, _ = next(d218.examples())
        got = dict(status="proved", audit={}, args={"gap": 2})
        with patch.object(d216, "_submit", return_value=got), patch.object(d217, "submit") as plan:
            plan.return_value = dict(status="proved", args={"gap": 1})
            with self.assertRaisesRegex(RuntimeError, "different evidence"):
                d218.submit(task, p)
            plan.return_value = dict(status="resource")
            self.assertEqual(d218.submit(task, p)["audit"]["plan"], "resource")
        with patch.object(d218, "submit", return_value=dict(status="proved", reason="incomplete")):
            with self.assertRaisesRegex(RuntimeError, "unexpected"):
                d218.run()

    def test_archive_fail_closed(self):
        controls = json.loads(REPORT.read_bytes())["cases"]
        with TemporaryDirectory() as tmp, patch.object(d218, "submit",
                side_effect=[c["result"] for c in controls]*2):
            out = Path(tmp) / "report.json"
            d218.run(write=out)
            self.assertEqual(out.read_bytes(), REPORT.read_bytes())
            with self.assertRaises(FileExistsError):
                d218.run(write=out)
            out.write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError, "differs"):
                d218.run(check=out)
