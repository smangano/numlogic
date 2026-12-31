import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import oel_quick as quick
import oel_scope as scope


def change(name, status="modified"):
    return {"filename": name, "status": status}


DOC = change("orbit-evolution-lab/ROADMAP.md")
SEARCH = change("orbit-evolution-lab/oel/d220search.py")
CORE = change("orbit-evolution-lab/oel/weighted_kernel.py")
PR = {"action": "synchronize", "number": 42, "before": "previous", "after": "head",
      "pull_request": {"head": {"sha": "head"}, "base": {"sha": "base"}, "labels": []}}


class Changes(unittest.TestCase):
    def test_roadmap_and_standalone_attachments(self):
        files = [DOC, change("MESSAGE_BOARD.md"),
                 change("claude/review/checks/oel-roadmap/Standalone.lean", "added")]
        self.assertEqual(scope.classify(files), ("docs", set()))
        for file in ("milestones/D220-search.md", "wolfram/D220Search.nb", "wolfram/D218Credit.wl"):
            self.assertEqual(scope.classify([change(scope.LAB + file)])[0], "docs")
        self.assertEqual(scope.classify([change("MESSAGE_BOARD.md")])[0], "skip")

    def test_focused_groups_accumulate(self):
        files = [DOC, SEARCH, change(scope.LAB + "tests/test_d219cut.py")]
        self.assertEqual(scope.classify(files), ("quick", {"test_d220*", "test_d219cut"}))
        self.assertEqual(scope.classify([change(scope.LAB + "oel/d221search.py", "added")]),
                         ("quick", {"test_d221*"}))

    def test_protected_and_unrecognized_inputs_always_win(self):
        for path in (
            "lean/SmallMachineSlow.lean", "lean/OELCoverage.lean", "lean/Another.lean",
            "mathlib/Proof.lean", "lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain",
            ".github/ci/oel_scope.py", ".github/workflows/orbit-evolution-lab.yml",
            ".github/workflows/oel-checks.yml", "orbit-lab/orbitlab/scan.py",
            "claude/review/checks/oel-d25b/results-test.txt", "claude/review/checks/oel-roadmap/Depth.lean",
            *(scope.LAB + name for name in (
                "oel/driver.py", "oel/d2proof.py", "oel/weighted_kernel.py", "oel/d214search.py",
                "oel/d217lean.py", "oel/d219.py", "oel/d220lean.py", "oel/new.py", "d2.py",
                "lean/D220Block.lean", "protocol/LANGUAGE.md", "milestones/M15-scoring-protocol.md",
                "experiments/groupings-sixth/replay.sh", "examples/d2/d220.json")),
        ):
            with self.subTest(path=path):
                for status in ("added", "modified", "removed"):
                    self.assertEqual(scope.classify([DOC, SEARCH, change(path, status)])[0], "full")

    def test_rename_and_deletion(self):
        for file in (dict(DOC, status="renamed", previous_filename=CORE["filename"]),
                     dict(SEARCH, status="removed"), dict(DOC, status="copied")):
            self.assertEqual(scope.classify([file])[0], "full")


class Routing(unittest.TestCase):
    @patch.object(scope, "reusable_run", return_value=None)
    @patch.object(scope, "api", return_value={"files": [DOC, CORE], "status": "diverged"})
    def test_entire_pr_including_earlier_protected_changes(self, api, reuse):
        self.assertEqual(scope.route("pull_request", PR, "merge", "1")[0], "full")
        api.assert_called_once_with("compare/base...head?per_page=1")

    @patch.object(scope, "reusable_run", return_value="https://example.com/run")
    def test_board_reuse_and_explicit_overrides(self, reuse):
        self.assertEqual(scope.route("pull_request", PR, "merge", "1")[0], "skip")
        labeled = dict(PR, pull_request=dict(PR["pull_request"], labels=[{"name": "full-ci"}]))
        self.assertEqual(scope.route("pull_request", labeled, "merge", "1")[0], "full")
        self.assertEqual(scope.route("pull_request", PR, "merge", "2")[0], "full")
        self.assertEqual(scope.route("workflow_dispatch", {}, "head", "1")[0], "full")
        reuse.assert_called_once()

    @patch.object(scope, "api")
    def test_schedule_since_last_success(self, api):
        last = {"workflow_runs": [{"head_sha": "base"}]}
        api.return_value = {"workflow_runs": []}
        self.assertEqual(scope.route("schedule", {}, "head", "1")[0], "full")
        api.return_value = last
        self.assertEqual(scope.route("schedule", {}, "base", "1")[0], "skip")
        for file, expected in ((DOC, "skip"), (SEARCH, "full"), (CORE, "full")):
            api.side_effect = [last, {"status": "ahead", "files": [file]}]
            self.assertEqual(scope.route("schedule", {}, "head", "1")[0], expected)

    @patch.object(scope, "api")
    def test_main_and_untrusted_diffs(self, api):
        for status, files, expected in (("ahead", [SEARCH], "quick"), ("ahead", [CORE], "full"),
                                        ("diverged", [DOC], "full"), ("ahead", [], "full"),
                                        ("ahead", [DOC] * 300, "full")):
            api.return_value = {"status": status, "files": files}
            self.assertEqual(scope.route("push", PR, "head", "1")[0], expected)

    def test_api_failure_and_stale_events_cannot_cancel_new_work(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "event").write_text(json.dumps(dict(PR, action="opened")))
            with patch.dict(os.environ, GITHUB_EVENT_PATH=str(folder / "event"),
                            GITHUB_EVENT_NAME="pull_request", GITHUB_RUN_ATTEMPT="1",
                            GITHUB_SHA="merge", GITHUB_RUN_ID="777", GITHUB_OUTPUT=str(folder / "out"),
                            GITHUB_STEP_SUMMARY=str(folder / "summary")):
                for result, mode, group in ((subprocess.CalledProcessError(1, "gh"), "full", "777"),
                                            ({"head": {"sha": "other"}}, "quick", "777"),
                                            ({"head": {"sha": "head"}}, "quick", "pr-42")):
                    (folder / "out").write_text("")
                    with patch.object(scope, "api", side_effect=[{"files": [SEARCH]}, result]):
                        scope.main()
                    output = (folder / "out").read_text().splitlines()
                    self.assertIn("mode=" + mode, output)
                    self.assertIn("group=" + group, output)


class Lightweight(unittest.TestCase):
    def test_missing_or_hostile_selectors_fail(self):
        for request in ([], ["test_no_such_oel_module*"], ["../test_file"], ["--help"]):
            with self.assertRaises(ValueError):
                quick.focused(request)

    def test_notebook_and_local_links(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            folder = root / "wolfram"
            folder.mkdir()
            (root / "README.md").write_text("[Guide](missing.md)")
            with self.assertRaisesRegex(ValueError, "Broken local link"):
                quick.public_files(root)
            (root / "missing.md").touch()
            (folder / "One.nb").write_text('Notebook[{"One.wl"}]')
            with self.assertRaisesRegex(ValueError, "Missing notebook"):
                quick.public_files(root)
            (folder / "One.wl").touch()
            quick.public_files(root)
