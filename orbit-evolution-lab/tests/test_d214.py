"""D2.14. Distinguish screening, deriving, proving and applying."""

import ast
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d214, d214apply, d214search as search


ARCHIVE = Path(__file__).resolve().parents[1] / "examples" / "d2" / "d214"


class Rediscovery(unittest.TestCase):
    def test_only_supplied_inputs(self):
        # Review guard, not a security sandbox. Also run outside the repo.
        tree = ast.parse(d214._GENERATOR.read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom):
                self.assertIn(node.module, {"dataclasses", "itertools"})
            if isinstance(node, ast.Import):
                self.assertEqual([n.name for n in node.names], ["json"])
            if isinstance(node, ast.Name):
                self.assertNotIn(node.id, ("open", "exec", "eval", "__import__"))
        found = d214.generate()
        self.assertEqual(found, search.search())
        self.assertEqual(found["search"], json.loads((ARCHIVE / "report.json").read_bytes())["search"])
        source = found["source"]
        self.assertEqual([l for l in source.splitlines() if l.startswith("import ")],
                         ["import D214Base"])
        base = (d214apply._LEAN / "D214Base.lean").read_text()
        self.assertEqual([l for l in base.splitlines() if l.startswith("import ")], ["import Std"])
        for word in ("OELPrice", "SmallMachine", "23649", "315", "axiom ", "sorry", "native_decide"):
            self.assertNotIn(word, source + base)
        for word in ("fee", "price", "recovered", "next q"):
            self.assertNotIn(word, base)

    def test_finite_filters_select_three_conjectures(self):
        table = search.screen()
        self.assertEqual([len(table[k]) for k in ("folds", "timing", "relations")], [60, 12, 5])
        survivors = list(search.proposals(table, None))
        self.assertEqual(survivors, [
            dict(op="add", envelope="pow2", guard="positive", index="i*g",
                 stride="positive", relation=r) for r in ("le", "lt", "eq")])
        # Perturb the grammar. A change in comparison changes the theorem.
        c, (_, _, lines) = search.find(table, omit="le")
        self.assertEqual(c["relation"], "lt")
        self.assertIn("p 0 (s (i+g)) < p 0 (s i)", search.emit(c, lines))
        counter = search.fold_failure("add", "any", "pow2")
        self.assertEqual(counter, dict(x=1, tail=0, fee=0))
        self.assertIsNone(search.fold_failure("add", "positive", "pow2"))

    def test_parent_links_and_controls(self):
        result = search.search()["search"]
        self.assertTrue(all(not a["proved"] for a in result["ablations"]))
        steps = result["steps"]
        self.assertGreater(result["facts"], len(steps))
        needed = {steps[-1]["id"]}
        for s in reversed(steps):
            self.assertIn(s["id"], needed)
            self.assertTrue(all(0 < i < s["id"] for i in s["uses"]))
            needed.update(s["uses"])
        # With no link between measurement and value there is still a
        # proof of repeated measurements. Crediting that would be wrong.
        for omit in ("induction", "smaller"):
            library = [r for r in search.rules(result["chosen"]) if r.name != omit]
            self.assertIsNotNone(search.derive(library, "hit P"))
            self.assertIsNone(search.derive(library, "hit X"))

    def test_reject_before_loading_scanners(self):
        source = d214.generate()["source"]
        bad = source.replace("  exact h11\n", "  exact h7\n")
        self.assertNotEqual(bad, source)
        with patch.object(d214apply, "_scanner_source", side_effect=AssertionError), \
                patch.object(d214apply, "_case", side_effect=AssertionError):
            with self.assertRaisesRegex(RuntimeError, "D214Schema.lean.*error"):
                d214apply.apply(bad)

    def test_archive_is_data_and_existing_directory_is_preserved(self):
        snapshot = {p.name: p.read_text() for p in ARCHIVE.iterdir()}
        with TemporaryDirectory() as temp, patch.object(d214, "build", return_value=snapshot):
            dest = Path(temp) / "run"
            self.assertEqual(d214.run(write=dest), d214.run(check=dest))
            with self.assertRaises(FileExistsError):
                d214.run(write=dest)
            (dest / "D214Schema.lean").write_text("not Lean")
            with self.assertRaisesRegex(ValueError, "replay differs"):
                d214.run(check=dest)
            (dest / "extra").touch()
            with self.assertRaisesRegex(ValueError, "file list"):
                d214.run(check=dest)
