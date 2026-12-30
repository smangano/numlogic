"""Attribution, portability and negative controls for the D2.13 diagnostic."""
from copy import deepcopy
from itertools import islice
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d28, d213, d213lang as lang, d213panel as panel
from oel.__main__ import read

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "examples/d2/d213-ingredients.json"


def runs(case):
    return {r["method"]: r for r in case["runs"] if r["source"] is None}


class Vocabulary(unittest.TestCase):
    def test_stream_semantics(self):
        rows = d28.decode(23649)
        self.assertEqual(lang.compile_term(rows, "scan(bit)"), tuple(q for q, _ in rows))
        self.assertEqual(lang.compile_term(rows, "parity(bit)"), (0, 1, 1, 0))
        self.assertEqual(lang.compile_term(rows, "lag(bit)"), (0, 1, 0, 1))
        self.assertEqual(lang.compile_term(rows, "seen(bit)"), (0, 1, 1, 1))
        # Skip consumes one wire. The outer lag must wait, even for an inverted bit.
        ops = lang.TERMS["lag(invert(skip(bit)))"]
        self.assertEqual(lang._step(rows, ops, (0, 0, 0), 0), (1, 0, 0))
        self.assertEqual(lang._step(rows, ops, (1, 0, 0), 0), (1, 0, 1))
        with self.assertRaises(ValueError):
            lang.compile_term(rows, "scan(" * 4 + "bit" + ")" * 4)

    def test_aliases_and_transfer_boundaries(self):
        rows = d28.decode(23649)
        omitted = lang.compile_term(rows, "scan(bit)")
        self.assertEqual(omitted, lang.compile_term(rows, "invert(scan(bit))"))
        others = dict(d213._options(rows, "without", "scan(bit)"))
        self.assertNotIn(omitted, others)
        self.assertEqual(len(others), len(lang.catalog(rows))-1)
        ordered = list(islice(d213._options(rows, "ordered"), d213.BUDGET))
        self.assertEqual(len(set(a for a, _ in ordered)), d213.BUDGET)
        self.assertNotEqual(omitted, lang.compile_term(d28.decode(11502), "scan(bit)"))

    def test_no_target_or_source_hints(self):
        task = panel.task(315)
        with patch.object(d213.d213fit, "fit", side_effect=AssertionError):
            for bad in (dict(task, code=315), dict(task, gap=2), dict(task, goal="clock"),
                        dict(task, rows=[[False, 0]]*6)):
                with self.assertRaises(ValueError):
                    d213.solve(bad)
            for bad in ({"definition": "scan(bit)", "pay": [1]},
                        {"definition": "reader(2,0)"}, {"definition": "bit"},
                        {"definition": ["scan"]}, {"definition": "scan(bit);"}):
                with self.assertRaises(ValueError):
                    d213.reuse(task, bad)

    def test_affine_aliases(self):
        a = dict(next=[0, 0], end=[1], pay=[1, 2], gap=1)
        b = dict(next=[0, 1, 0, 1], end=[0, 0], pay=[3, 6, 3, 6], gap=1)
        audit = panel.price_comparison(a, b)
        self.assertFalse(audit["equal"]["equal"])
        self.assertTrue(audit["affine"]["equal"])
        b["pay"][3] += 1
        self.assertFalse(panel.price_comparison(a, b)["affine"]["equal"])

    def test_replay_binds_syntax_and_credit_before_lean(self):
        with patch.object(d213.d27lean, "replay_table", side_effect=AssertionError):
            for field, bad in (("definition", "parity(bit)"), ("certificate", "../somewhere")):
                case = read(REPORT)["cases"][0]
                case["runs"][0]["winner"][field] = bad
                with self.assertRaises(ValueError):
                    d213.replay([case])

    def test_fresh_assembly_rejects_tampering(self):
        report = read(REPORT)
        self.assertEqual(json.loads(d213.encode(report)), report)
        with patch.object(panel, "build", return_value=report), \
                patch.object(d213, "replay", side_effect=AssertionError):
            for key, value in (("source", 315), ("winner", None), ("attempts", True)):
                bad = deepcopy(report)
                bad["cases"][0]["runs"][0][key] = value
                with self.assertRaises(ValueError):
                    panel.verify(bad, replay=True)

    def test_hand_checked_removal_obstructions(self):
        # For a single state, length growth with no loss of either bit is fatal.
        for case in read(REPORT)["cases"]:
            by = runs(case)
            if "remove" not in by:
                continue
            self.assertEqual(by["base"]["trace"], by["remove"]["trace"])
            self.assertEqual([t["gap"] for t in by["base"]["trace"]], [1, 2])
            for t in by["remove"]["trace"]:
                x = t["witness"]
                y = d213.scanner.orbit(case["rows"], x, t["gap"])[-1]
                self.assertGreater(y.bit_length(), x.bit_length())
                self.assertGreaterEqual(y.bit_count(), x.bit_count())
                self.assertGreaterEqual(y.bit_length()-y.bit_count(), x.bit_length()-x.bit_count())

    def test_credit_excludes_duplicates_and_base_wins(self):
        cases = read(REPORT)["cases"]
        summary = panel.attribution(cases)
        self.assertEqual(summary["ahead_of_controls"], [])
        self.assertEqual(summary["controls_only"], [])
        self.assertEqual(summary["replacements"], summary["restored"])
        self.assertEqual(summary["same_price"], [23649])
        sent = summary["transfer"]
        self.assertEqual((sent["total"], sent["base_first"], sent["no_proof"]), (20, 4, 8))
        self.assertEqual(sent["added_over_base"], 8)
        self.assertEqual(len(sent["distinct_additions"]), 6)


@unittest.skipUnless(shutil.which("z3"), "Z3 is required for regeneration")
class Rebuild(unittest.TestCase):
    def test_controls_and_transfer(self):
        report = panel.build()
        self.assertEqual(report, read(REPORT))
        cases = {c["code"]: c for c in report["cases"]}
        self.assertEqual(tuple(cases), panel.PANEL)
        self.assertIsNone(d213.extract(cases[315]))
        self.assertIsNone(d213.extract(cases[7998]))
        for c in cases.values():
            by = runs(c)
            for r in c["runs"]:
                self.assertLessEqual(r["attempts"], d213.BUDGET*2)
                if r["method"] == "transfer":
                    self.assertNotEqual(r["source"], c["code"])
                    self.assertEqual(d213.extract(cases[r["source"]]), {"definition": r["ingredient"]})
                    if r["winner"] and not by["base"]["winner"]:
                        self.assertEqual(r["winner"]["reader"]["next"], r["instantiated"])
            if "restore" in by:
                self.assertIsNone(by["remove"]["winner"])
                self.assertEqual(by["restore"]["winner"], by["generate"]["winner"])
                self.assertNotEqual(by["without"]["winner"]["reader"]["next"],
                                    by["generate"]["winner"]["reader"]["next"])
        self.assertTrue(runs(cases[23649])["without"]["comparison"]["equal"]["equal"])
        self.assertFalse(runs(cases[25902])["without"]["comparison"]["affine"]["equal"])
        self.assertEqual(sum(c["counter"]["winner"] is not None for c in cases.values()), 2)

    def test_cli_handoff_from_another_directory(self):
        with TemporaryDirectory() as tmp:
            def invoke(code, *args):
                path = Path(tmp) / "table.json"
                path.write_text(json.dumps(panel.task(code)))
                return subprocess.run([sys.executable, "-B", "-S", str(ROOT/"d2.py"),
                                       "ingredients", "--task", str(path), *args],
                                      cwd=tmp, text=True, capture_output=True, timeout=60)

            first = invoke(23649, "--save-definition", "term.json")
            self.assertEqual(first.returncode, 0, first.stderr)
            self.assertEqual(read(Path(tmp)/"term.json"), {"definition": "scan(bit)"})
            second = invoke(25902, "--use", "term.json")
            self.assertEqual(second.returncode, 0, second.stderr)
            base, transfer = json.loads(second.stdout)["runs"]
            self.assertIsNone(base["winner"])
            self.assertNotEqual(transfer["winner"]["reader"],
                                json.loads(first.stdout)["runs"][0]["winner"]["reader"])
            self.assertNotEqual(invoke(11502, "--save-definition", "term.json").returncode, 0)
