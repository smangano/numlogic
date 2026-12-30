"""Post-search replay of the two familiar M14 claims."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d214, d214apply


EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
SCHEMA = EXAMPLES / "d2" / "d214" / "D214Schema.lean"


class PostSearch(unittest.TestCase):
    def test_scanner_dependencies_stop_at_semantics(self):
        sources = b"".join(d214apply._scanner_source(n) for n in d214apply._SCANNER_LINES)
        for name in (b"def run ", b"def Cycles ", b"theorem run_add ", b"theorem start_eq "):
            self.assertIn(name, sources)
        for name in (b"NoRepeat", b"repeat_of_bounded", b"finite_max", b"Valid.escape"):
            self.assertNotIn(name, sources)
        step = (d214apply._LEAN / "OELStep.lean").read_text()
        self.assertEqual([s for s in step.splitlines() if s.startswith("import ")],
                         ["import SmallMachineGrowth"])
        for name in ("Cycles", "run_add", "width_bound", "Valid.cycles"):
            self.assertNotIn(name, step)

    def test_only_claims_needed_and_rows_bound_to_code(self):
        original = json.loads((EXAMPLES / "m14" / "23649.json").read_text())
        claim = original["candidate"]
        expected = d214apply._case(23649)
        with TemporaryDirectory() as tmp, patch.object(d214apply, "_FIXTURES", Path(tmp)):
            path = Path(tmp) / "23649.json"
            path.write_text(json.dumps({"candidate": claim}))
            self.assertEqual(d214apply._case(23649), expected)
            claim["rows"][1][1] ^= 1
            path.write_text(json.dumps({"candidate": claim}))
            with self.assertRaisesRegex(ValueError, "encode"):
                d214apply._case(23649)
            claim["rows"][1][1] ^= 1
            claim["args"]["pay"][0] = True
            path.write_text(json.dumps({"candidate": claim}))
            with self.assertRaisesRegex(ValueError, "pay"):
                d214apply._case(23649)

    def test_incomplete_or_untrusted_axiom_reports_fail(self):
        for report in ("", "'other' does not depend on any axioms",
                       "'D214.recovered' depends on axioms: [propext, sorryAx]"):
            with self.subTest(report=report), self.assertRaises(RuntimeError):
                d214apply._audit(lambda *args: report, "D214Schema", ["D214.recovered"])

    def test_kernel_rechecks_both_claims(self):
        source = d214.generate()["source"]
        self.assertEqual(source, SCHEMA.read_text())
        result = d214apply.apply(source)
        self.assertEqual([(m["code"], m["gap"], m["credits"]) for m in result["cases"]],
                         [(23649, 1, 9), (315, 2, 38)])
        self.assertIn("D214.recovered", result["D214Local.lean"])
        for meta in result["cases"]:
            code = meta["code"]
            claim = json.loads((EXAMPLES / "m14" / f"{code}.json").read_text())["candidate"]
            self.assertEqual((meta["rows"], meta["reader"]), (claim["rows"], claim["args"]))
            self.assertIn(f"Cycles {code} := D214.fromValid checked", result["D214Examples.lean"])

    def test_kernel_rejects_missing_credits(self):
        with patch("oel.d27lean._credits", return_value=[]):
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                d214apply.apply(d214.generate()["source"])
