"""No submission is ever run on the host to diagnose an unavailable sandbox."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import examsandbox as sandbox


class Policy(unittest.TestCase):
    def test_only_host_compiler_invocations(self):
        for cmd, output in [
                (["lean", "--plugin=x", "A.lean"], None),
                (["lean", "--run", "A.lean"], None),
                (["lean", "-j8", "A.lean"], None),
                (["lean", "-M0", "A.lean"], None),
                (["lean", "-o", "B.olean", "A.lean"], None),
                (["lean", "../A.lean"], None),
                (["lean", "A.lean"], "../export.terms"),
                (["lean", "-o", "A.olean", "A.lean"], "export.terms"),
                (["leanchecker", "-v", "--fresh"], None),
                (["leanchecker", "-v", "X"], "export.terms"),
                (["leanchecker", "-v"], None),
                (["false"], None)]:
            with self.subTest(cmd=cmd), self.assertRaises(ValueError):
                sandbox._arguments(cmd, output, 4096)

    def test_private_workdir_and_host_toolchain_required(self):
        with self.assertRaises(ValueError):
            sandbox.Runner(Path(__file__).parent)
        with TemporaryDirectory() as tmp:
            with patch.dict(os.environ, {"ELAN_HOME": tmp}), self.assertRaises(
                    sandbox.ExamError) as exc:
                sandbox.Runner(tmp)
            self.assertEqual(exc.exception.status, "unavailable")
            Path(tmp).chmod(0o755)
            with self.assertRaises(ValueError):
                sandbox.Runner(tmp)

    def test_budget_failures_are_distinct(self):
        for code, log, status in [
                (1, "bwrap: unavailable", "unavailable"),
                (71, "sandbox-exec: sandbox_apply: operation not permitted", "unavailable"),
                (1, "error: maximum heartbeats exceeded", "resource"),
                (1, "error: application type mismatch", "rejected"),
                (-9, "", "resource")]:
            with self.assertRaises(sandbox.ExamError) as exc:
                sandbox.Runner._check(code, log)
            self.assertEqual(exc.exception.status, status)


@unittest.skipUnless(os.environ.get("OEL_EXAM_NATIVE") == "1",
                     "native Lean, replay and isolation checks require OEL_EXAM_NATIVE=1")
class Isolation(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.runner = sandbox.Runner(self.cwd)

    def test_compile_import_and_replay(self):
        self.assertEqual(self.runner.run(["lean", "--short-version"]).strip(), "4.29.0")
        for name, text in [("Probe", "theorem probe : True := True.intro"),
                           ("ReadProbe", "import Probe\n#print axioms probe")]:
            (self.cwd / f"{name}.lean").write_text(text + "\n")
            report = self.runner.run(["lean", "-DwarningAsError=true", "-o",
                                      f"{name}.olean", f"{name}.lean"])
        self.assertIn("'probe' does not depend on any axioms", report)
        output = self.runner.run(["leanchecker", "-v", "Probe", "ReadProbe"])
        self.assertEqual(sorted(output.splitlines()), ["replaying Probe", "replaying ReadProbe"])

    def test_explicit_transfer_only(self):
        (self.cwd / "input.terms").write_text("value")
        (self.cwd / "Test.lean").write_text('''
#eval do
  let text ← IO.FS.readFile "input.terms"
  try
    IO.FS.writeFile "input.terms" "changed"
  catch _ =>
    IO.FS.writeFile "export.terms" (text ++ "!")
''')
        self.runner.run(["lean", "Test.lean"], export="export.terms")
        self.assertEqual((self.cwd / "export.terms").read_text(), "value!")
        with self.assertRaises(ValueError):
            self.runner.run(["lean", "Test.lean"], export="export.terms")

    def test_no_environment_repository_children_or_external_files(self):
        sibling = self.cwd / "host-only"
        sibling.write_text("not an input")
        sentinel = self.cwd / "outside"
        repo_path = str(sandbox._REPO / "lean-toolchain")
        (self.cwd / "Test.lean").write_text('''
def blocked (io : IO Unit) : IO Bool := do
  try
    io
    return false
  catch _ => return true

def probe : IO Unit := do
  let noSecret := (← IO.getEnv "EXAM_CANARY").isNone
  let noSibling ← blocked (discard (IO.FS.readFile ''' + json.dumps(str(sibling)) + '''))
  let noRepo ← blocked (discard (IO.FS.readFile ''' + json.dumps(repo_path) + '''))
  let noWrite ← blocked (IO.FS.writeFile ''' + json.dumps(str(sentinel)) + ''' "changed")
  let noChild ← blocked (discard (IO.Process.output
    { cmd := (← IO.appPath).toString, args := #["--short-version"] }))
  IO.println [noSecret, noSibling, noRepo, noWrite, noChild]

#eval probe
''')
        with patch.dict(os.environ, {"EXAM_CANARY": "must not pass"}):
            result = self.runner.run(["lean", "Test.lean"])
        self.assertEqual(result.strip(), "[true, true, true, true, true]")
        self.assertFalse(sentinel.exists())

    def test_symlink_input_and_no_unconfined_retry(self):
        (self.cwd / "Test.lean").symlink_to(sandbox._REPO / "lean-toolchain")
        with self.assertRaises(ValueError):
            self.runner.run(["lean", "Test.lean"])
        with patch.object(sandbox, "_launch", side_effect=OSError("isolation unavailable")), \
                patch.object(sandbox.subprocess, "Popen") as popen, self.assertRaises(
                    sandbox.ExamError) as exc:
            self.runner.run(["lean", "--short-version"])
        popen.assert_not_called()
        self.assertEqual(exc.exception.status, "unavailable")

    def test_time_and_output_termination(self):
        for body, budgets in [("#eval IO.sleep 3000", {"timeout": .35}),
                              ('#eval IO.println "out of room"', {"output_bytes": 5})]:
            (self.cwd / "Test.lean").write_text(body + "\n")
            with self.subTest(body=body), self.assertRaises(sandbox.ExamError) as exc:
                sandbox.Runner(self.cwd, **budgets).run(["lean", "Test.lean"])
            self.assertEqual(exc.exception.status, "resource")


if __name__ == "__main__":
    unittest.main()
