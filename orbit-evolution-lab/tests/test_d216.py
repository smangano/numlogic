"""D2.16 integration. CI also reruns every control in its own Lean workspace."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d214apply, d216, d216lean, weighted_kernel
from oel.d216controls import escape_term, examples, rows


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "examples/d2/d216"
INPUTS = ROOT / "examples/d2/d216-inputs"
PRICE = dict(kind="price", reader="bit", gap=1)
TASK = dict(rows=rows(315), goal="cycles")


def cli(*args):
    return subprocess.run([sys.executable, "-B", "-S", str(ROOT / "d2.py"), "gate", *args],
                          capture_output=True, text=True, timeout=30)


class Challenge(unittest.TestCase):
    def test_exact_target_and_rows(self):
        for code in d216.PRACTICE | {21566}:
            cycle = d216lean.task_source(dict(TASK, rows=rows(code)))
            escape = d216lean.task_source(dict(rows=rows(code), goal="escape"))
            self.assertIn(f"def Target : Prop := SmallMachineBound.Cycles {code}\n", cycle)
            self.assertIn(f"def Target : Prop := ∃ x : Nat, SmallMachineSlow.Escapes {code} x\n", escape)
            self.assertIn(f"SmallMachineSlow.Flushes {code} := by decide +kernel", cycle)
            for i, (q, b) in enumerate(rows(code)):
                self.assertIn(f"SmallMachineSlow.row {code} {i//2} {i%2} = {2*q+b}", cycle)
        for bad in (dict(TASK, rows=rows(315)[:5]), dict(TASK, rows=[[0, 1]]*6),
                    dict(TASK, goal="either"), dict(TASK, code=315), dict(TASK, goal=False)):
            with self.assertRaises(ValueError):
                d216lean.task_source(bad)

    def test_disjunction_would_be_solvable_without_studying_any_scanner(self):
        with weighted_kernel._workspace() as (_, compile_module, replay):
            compile_module("SmallMachineSlow", d216lean._slow())
            compile_module("SmallMachineBound", weighted_kernel._core("SmallMachineBound"))
            compile_module("D216Either", (ROOT / "lean/D216Either.lean").read_bytes())
            replay(["SmallMachineSlow", "SmallMachineBound", "D216Either"])
            d214apply._audit(compile_module, "D216Either", ["D216.either"])

    def test_direct_proof_can_refer_to_the_task_without_a_number_or_fitter(self):
        term = escape_term()
        self.assertNotIn("21566", json.dumps(term))
        with patch.object(d216.d216plans, "search", side_effect=AssertionError):
            result = d216._check(dict(rows=rows(21566), goal="escape"), dict(kind="term", term=term))
        self.assertEqual(result["status"], "proved")
        self.assertEqual(result["trace"], [])

    def test_scope_and_goal_checks_precede_search(self):
        with (patch.object(d216.d216plans, "search", side_effect=AssertionError),
              patch.object(d216lean, "verify", side_effect=AssertionError)):
            for task, proposal in ((dict(TASK, rows=rows(0)), PRICE),
                                   (dict(TASK, rows=rows(21566)), PRICE),
                                   (dict(TASK, goal="escape"), PRICE),
                                   (TASK, dict(kind="increase")),
                                   (TASK, dict(kind="lean", source="#eval 0"))):
                self.assertEqual(d216._check(task, proposal)["status"], "unsupported")
            for proposal in (None, dict(PRICE, rows=rows(7998)),
                             dict(kind="term", term=["const", "sorryAx", [0]]),
                             dict(kind="term", term=["nat", 42], goal="escape")):
                self.assertEqual(d216._check(TASK, proposal)["status"], "rejected")

    def test_bad_fitted_proof_invalidates_the_run(self):
        with patch.object(d216lean, "verify", side_effect=ValueError("bad certificate")):
            with self.assertRaisesRegex(RuntimeError, "independent replay"):
                d216._check(dict(rows=rows(21566), goal="escape"), dict(kind="increase"))

    def test_one_off_submission_and_cli_errors(self):
        task = INPUTS / "315.json"
        result = cli("--task", task, "--proposal", INPUTS / "conflict.json")
        self.assertEqual(result.returncode, 0, result.stderr)
        cases = json.loads((ARCHIVE / "report.json").read_text())["cases"]
        self.assertEqual(json.loads(result.stdout), next(c["result"] for c in cases if c["id"] == "conflict"))
        self.assertIn("supply --task", cli("--task", task).stderr)
        with TemporaryDirectory() as tmp:
            proposal = Path(tmp) / "bad.json"
            proposal.write_text('{"kind":"increase","kind":"price"}')
            self.assertIn("duplicate JSON key", cli("--task", task, "--proposal", proposal).stderr)
        with self.assertRaisesRegex(ValueError, "128 KiB"):
            d216.submit(TASK, dict(kind="term", term="a"*131072))

    def test_timeout_does_not_count_as_a_miss(self):
        with patch.object(d216, "_LIMIT_SECONDS", 0), self.assertRaisesRegex(RuntimeError, "wall limit"):
            d216.submit(TASK, PRICE)

    def test_control_identity_and_byte_replay(self):
        archive = json.loads((ARCHIVE / "report.json").read_bytes())
        cases = {c["id"]: c for c in archive["cases"]}
        self.assertEqual(list(cases), [x[0] for x in examples()])
        for key, _, code, goal, proposal, expected in examples():
            task = dict(rows=rows(code), goal=goal)
            result = cases[key]["result"]
            self.assertEqual(result["status"], expected)
            self.assertEqual(result["target_sha256"], sha256(d216lean.task_source(task).encode()).hexdigest())
            self.assertEqual(result["proposal_sha256"], sha256(d216._encode(proposal)).hexdigest())
        for path in INPUTS.glob("*.json"):
            key = path.stem
            expected = (next(c["task"] for c in cases.values() if c["code"] == int(key))
                        if key.isdecimal() else cases[key]["proposal"])
            self.assertEqual(json.loads(path.read_bytes()), expected)
        with TemporaryDirectory() as tmp, patch.object(d216, "controls", return_value=archive):
            path = Path(tmp) / "archive"
            d216.run(write=path)
            d216.run(check=path)
            with self.assertRaises(FileExistsError):
                d216.run(write=path)
            (path / "report.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "differs"):
                d216.run(check=path)
