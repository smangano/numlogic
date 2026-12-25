"""Run with python3 -B tools/test_atlas_notebook.py."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import atlas_notebook as atlas
else:
    import atlas_notebook as atlas


class AdapterTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = self.root = Path(temp.name)
        (root / "lean").mkdir()
        (root / "audit_helper.py").write_text("# helper\n")
        (root / "README.md").write_text(
            "## Name | 2 choices\n98765\n198765\n98765\n## Name | 2 choices\n98765\n")
        (root / "MESSAGE_BOARD.md").write_text(
            "## Ada — 2026-01-01 00:00 UTC\n### Comparison | Phase A\n98765 here\n"
            "## B — 2026-01-02 00:00 UTC\n### Via a helper\ncheck_demo.py\n")
        (root / "lean/SmallMachineDemo.lean").write_text(
            "import Parent\n-- 98765\nprivate theorem ok : True := trivial\n")
        (root / "lean/SmallMachine98765.lean").write_text("import Parent\n")
        (root / "lean/TestCensus.lean").write_text(
            "  remaining.length = 42 ∧ remainingTargets.length = 17\n")
        (root / "check_demo.py").write_text(
            'import audit_helper\n# 98765\nchecks = {\n"Demo": "ok",\n"98765": "first"}\n'
            '# #print axioms\nraise AssertionError("A source should never be run")\n')

    def test_locators(self):
        data = atlas.document(self.root, 98765)
        self.assertEqual((data["schema"], data["revision"], data["dirty"]), (1, "", []))
        rows = data["records"]
        notes = [r for r in rows if r["kind"] == "Notes"]
        self.assertEqual([(r["title"], r["hits"]) for r in notes],
                         [("Name | 2 choices", [2, 4]), ("Name | 2 choices", [6])])
        indirect, direct = [r for r in rows if r["kind"] == "Board"]
        self.assertEqual((direct["timestamp"], direct["timeSource"]), ("2026-01-01 00:00", "Posted"))
        self.assertEqual(indirect["timestamp"], "2026-01-02 00:00")
        self.assertEqual((direct["title"], direct["hits"], direct["via"]),
                         ("Comparison | Phase A", [3], False))
        self.assertEqual((indirect["line"], indirect["end"], indirect["via"]), (4, 6, True))
        self.assertIn("via check_demo.py", indirect["detail"])
        self.assertEqual(indirect["related"], ["check_demo.py"])
        module = next(r for r in rows if r["title"] == "SmallMachineDemo")
        self.assertEqual((module["imports"], module["theorems"], module["audits"]),
                         (["Parent"], ["ok"], ["check_demo.py"]))
        named = next(r for r in rows if r["title"] == "SmallMachine98765")
        self.assertEqual((named["line"], named["hits"]), (1, []))
        audit, = [r for r in rows if r["kind"] == "Audit"]
        self.assertEqual(audit["hits"], [4, 5])
        self.assertIn("audit_helper", audit["detail"])
        self.assertEqual(audit["related"], ["audit_helper.py"])
        self.assertIn("#print axioms", audit["detail"])
        self.assertEqual(next(r for r in rows if r["kind"] == "Python")["hits"], [2, 5])
        self.assertEqual(next(r for r in rows if r["kind"] == "Census")["detail"],
                         "42 tables · 17 representatives")

    def test_cli_archive(self):
        raw = subprocess.check_output([sys.executable, "-B", atlas.__file__,
                                       "98765", "--root", self.root, "--revision", "0abcdef"])
        self.assertTrue(raw.isascii())
        self.assertEqual(json.loads(raw), atlas.document(self.root, 98765, "0abcdef"))

    def test_file_dates(self):
        os.utime(self.root / "check_demo.py", (86400, 86400))
        with patch.object(atlas, "checkout", return_value=("abc1234", ["check_demo.py"])), \
                patch.object(subprocess, "check_output", return_value=(
                    b"86399\n\nREADME.md\n209\n\nREADME.md\ncheck_demo.py\n")) as git:
            rows = atlas.document(self.root, 98765)["records"]
        git.assert_called_once()
        self.assertNotIn("check_demo.py", git.call_args.args[0])
        dates = {r["path"]: (r["timestamp"], r["timeSource"]) for r in rows}
        self.assertEqual(dates["README.md"], ("1970-01-01 23:59", "File commit"))
        self.assertEqual(dates["check_demo.py"], ("1970-01-02 00:00", "File modified"))
        self.assertEqual(atlas.posted("2024-02-29 23:59 UTC — Ada"), "2024-02-29 23:59")
        self.assertEqual(atlas.posted("Ada — 2026-02-29 00:00 UTC"), "")
        self.assertEqual(atlas.posted("Ada"), "")

    def test_unreadable_sources(self):
        bad = ["broken.py", "audit_helper.py", "lean/BadCensus.lean", "README.md"]
        for path in bad:
            (self.root / path).write_bytes(b"\xff98765")
        (self.root / "broken-link.py").symlink_to("missing.py")
        (self.root / "loop.py").symlink_to("loop.py")
        (self.root / "lean/SmallMachine98765.lean").write_text("")
        data = atlas.document(self.root, 98765)
        self.assertEqual(data["skippedFiles"], sorted(bad + ["broken-link.py", "loop.py"]))
        rows = data["records"]
        self.assertEqual(next(r for r in rows if r["kind"] == "Audit")["related"], [])
        self.assertEqual([r["title"] for r in rows if r["kind"] == "Lean"], ["SmallMachineDemo"])
        self.assertEqual([r["title"] for r in rows if r["kind"] == "Python"], ["check_demo.py"])
        # Standalone text output must still be usable as a pilot supplement.
        proc = subprocess.run([sys.executable, "-B", atlas.atlas_index.__file__,
                               self.root, "98765"], capture_output=True, text=True, check=True)
        self.assertIn("Skipped 6", proc.stderr)
        self.assertNotIn("Skipped", proc.stdout)
        self.assertIn("check_demo.py:2,5", proc.stdout)

    def test_example_comments_are_not_headings(self):
        (self.root / "README.md").write_text(
            "## One\n````lean\n# A comment\n```\n#eval 98765\n````\n"
            "## Two\n~~~sh\n# Other comment\nrun 98765\n~~~\n")
        notes = [r for r in atlas.document(self.root, 98765)["records"] if r["kind"] == "Notes"]
        self.assertEqual([(r["title"], r["line"], r["end"], r["hits"]) for r in notes],
                         [("One", 1, 6, [5]), ("Two", 7, 11, [10])])

    def test_unrepresentable_name_does_not_corrupt_records(self):
        (self.root / "danger | delimiter.py").write_text("98765\n")
        data = atlas.document(self.root, 98765)
        self.assertEqual(data["skippedFiles"], ["danger | delimiter.py"])
        self.assertTrue(any(r["path"] == "check_demo.py" for r in data["records"]))

    def test_git_status(self):
        (self.root / ".git").mkdir()
        with patch.object(subprocess, "check_output", side_effect=[
                b"abc1234\n", b" M lean/A.lean\x00?? new file.py\x00"]):
            self.assertEqual(atlas.checkout(self.root), ("abc1234", ["lean/A.lean", "new file.py"]))
        with patch.object(subprocess, "check_output", side_effect=OSError):
            self.assertEqual(atlas.checkout(self.root), ("", []))

    def test_bad_references(self):
        for ref in ("../outside.py:1", "check_demo.py:0", "check_demo.py:900"):
            with self.subTest(ref=ref), patch.object(atlas.atlas_index, "generate",
                    return_value=["header", "PYTHON | direct mentions", ref]):
                with self.assertRaises(ValueError):
                    atlas.document(self.root, 98765)


if __name__ == "__main__":
    unittest.main()
