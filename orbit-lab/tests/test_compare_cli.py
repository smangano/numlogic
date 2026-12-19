"""End-to-end checks of pair reports, edit replay and the notebook invocation."""

from decimal import Decimal
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parents[1]
PAIR = ("examples/3729-a.json", "examples/3729-b.json")


def compare(*args):
    return subprocess.run(
        [sys.executable, "-B", "-m", "orbitlab", "compare", *args],
        cwd=ROOT, capture_output=True, encoding="utf-8", timeout=10,
    )


class CompareCommandTests(unittest.TestCase):
    def report(self, *args):
        result = compare(*args)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        report = json.loads(result.stdout)
        self.assertEqual(report["format"], "orbit-lab.comparison.v1")
        return report

    def test_notebook_order_and_3729_hit(self):
        r = self.report("--cutoff", "512", "--small-cutoff", "256", "--deadline", "32",
                        "--horizon", "32", "--max-bits", "8192", "--max-steps", "4096", "--", *PAIR)
        self.assertEqual((r["baseline"]["cutoff"], r["baseline"]["outcome"]), (256, "both_pass"))
        self.assertEqual((r["cutoff"], r["outcome"]), (512, "one_pass"))
        self.assertEqual((r["same_values_below"], r["first_different_input"]), (3, "3"))
        self.assertIs(r["hit"], True)
        edit = r["pair"]["edit"]
        self.assertEqual((edit["kind"], edit["path"], edit["before"], edit["after"]),
                         ("operator", [1, 2, 0], "xor", "add"))
        a, b = r["parent"], r["child"]
        self.assertEqual((a["tested"], a["passed"], b["tested"], b["passed"]), (510, 509, 510, 510))
        self.assertEqual((a["first_failure"], a["minimum_failure"], a["minimum_width"]), ("504", "504", 9))
        focus = r["focus"]
        self.assertEqual(focus["parent"]["stop_reason"], "horizon")
        self.assertIsNone(focus["parent"]["witness"])
        self.assertEqual(focus["parent"]["trace"]["states"], [str(504 << t) for t in range(33)])
        self.assertEqual(focus["child"]["trace"]["states"], ["504", "0"])
        self.assertEqual(a["misses"], [{k: v for k, v in focus["parent"].items() if k != "trace"}])

    def test_unresolved_seed_prevents_confirmation(self):
        r = self.report(*PAIR, "--cutoff", "80", "--small-cutoff", "64",
                        "--deadline", "32", "--max-bits", "10")
        self.assertEqual((r["parent"]["status"], r["child"]["status"]), ("unknown", "pass"))
        self.assertEqual(r["outcome"], "inconclusive")
        self.assertIsNone(r["hit"])
        self.assertEqual(r["parent"]["unknowns"], [{
            "format": "orbit-lab.analysis.v1", "rule": "Pair 3729 A", "seed": "79",
            "deadline": 32, "horizon": 32, "max_bits": 10, "answer": "unknown",
            "stop_reason": "bit_limit", "ticks": 4, "last_state": "1024", "witness": None,
        }])

    def test_late_descent_retained_away_from_focus(self):
        r = self.report("examples/5638.json", "examples/5638-b.json", "--cutoff", "1009",
                        "--deadline", "64", "--horizon", "96", "--focus-seed", "2")
        for side in ("parent", "child"):
            self.assertEqual(r["focus"][side]["seed"], "2")
        miss, = r["parent"]["misses"]
        self.assertEqual((miss["seed"], miss["answer"], miss["stop_reason"]), ("1008", "no", "descent"))
        self.assertEqual(miss["witness"], {"kind": "descent", "tick": 86, "value": "0"})

    def test_compact_hit_keeps_minimum_and_focused_evidence(self):
        args = ("examples/16813.json", "examples/16813-b.json", "--cutoff", "4096",
                "--small-cutoff", "256", "--deadline", "64", "--horizon", "96", "--focus-seed", "4015")
        full = self.report(*args)
        result = compare(*args, "--evidence-limit", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        r = json.loads(result.stdout)
        self.assertEqual(r["format"], "orbit-lab.comparison-summary.v1")
        self.assertIs(r["hit"], True)
        self.assertEqual(r["parent"]["miss_count"], 4)
        self.assertEqual(r["parent"]["minimum_failure"], "4009")
        self.assertEqual(r["parent"]["misses"], full["parent"]["misses"][:1])
        self.assertEqual(r["focus"], full["focus"])
        self.assertEqual(r["focus"]["parent"]["seed"], "4015")

    def test_generated_rules_replay_as_supplied_files(self):
        options = ("--cutoff", "32", "--deadline", "4")
        args = ("--generate", "configs/demo.json", "--index", "1", *options)
        generated = self.report(*args)
        self.assertEqual(generated, self.report(*args))
        self.assertEqual(generated["generator"]["index"], 1)
        with TemporaryDirectory() as directory:
            files = [Path(directory) / f"{side} rule.json" for side in ("parent", "child")]
            for path, side in zip(files, ("parent", "child")):
                path.write_text(json.dumps(generated["pair"][side]), encoding="utf-8")
            replay = self.report(*files, *options)
        self.assertEqual(replay["pair"]["pair_id"], generated["pair"]["pair_id"])
        for key in ("parent", "child", "outcome", "focus"):
            self.assertEqual(replay[key], generated[key])

    def test_wide_rule_literals_keep_numeric_form_and_digest(self):
        digits = "1" + "0" * 5000
        with TemporaryDirectory() as directory:
            files = [Path(directory) / f"{op}.json" for op in ("and", "xor")]
            for path in files:
                path.write_text('{"format":"orbit-lab.rule.v1","name":"wide",'
                                f'"expr":["{path.stem}","x",{digits}]}}', encoding="utf-8")
            result = compare(*files, "--cutoff", "3", "--deadline", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        pair = json.loads(result.stdout, parse_int=Decimal)["pair"]
        for side, subtree in (("parent", "old_subtree"), ("child", "new_subtree")):
            self.assertEqual(pair[side]["expr"][2], Decimal(digits))
            self.assertEqual(pair["edit"][subtree], pair[side]["expr"])
        context = f'["operator",[null,"x",{digits}]]'.encode("ascii")
        self.assertEqual(pair["family_id"], "family.v1:" + hashlib.sha256(context).hexdigest())

    def test_invalid_requests_emit_no_partial_comparison(self):
        valid_range = ("--cutoff", "8", "--deadline", "4")
        for args in [
            (), (PAIR[0],), (PAIR[0], PAIR[0]), (PAIR[0], "examples/shortcut.json"),
            (*PAIR, "--generate", "configs/demo.json"), (*PAIR, "--focus-seed", "8"),
            (*PAIR, "--horizon", "3"), (*PAIR, "--max-steps", "0"),
            (*PAIR, "--horizon", "100", "--max-steps", "50"), (*PAIR, "--evidence-limit", "0"),
            (*PAIR, "--small-cutoff", "8"), (*PAIR, "--small-cutoff", "9"),
            (*PAIR, "--max-seeds", "5"), (*PAIR, "--index", "0"),
            ("--generate", "configs/demo.json", "--index", "-1"),
        ]:
            with self.subTest(args=args):
                self.assert_rejected(*args, *valid_range)
        self.assert_rejected(*PAIR, "--cutoff", "2", "--deadline", "4")

    def assert_rejected(self, *args):
        result = compare(*args)
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertTrue(result.stderr.strip())
        self.assertNotIn("Traceback", result.stderr)
