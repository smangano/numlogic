import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import board_update as board


POST = {"filename": "MESSAGE_BOARD.md", "status": "modified"}
ATTACHMENT = {"filename": "claude/review/checks/oel-d220/all_tables.py", "status": "added"}
EVENT = {"action": "synchronize", "before": "old", "after": "new", "number": 160,
         "pull_request": {"head": {"sha": "new"}, "base": {"sha": "base"}}}
DIFF = {"status": "ahead", "files": [POST]}
RUN = {"id": 7, "head_sha": "old", "pull_requests": [{"number": 160}],
       "status": "completed", "conclusion": "success", "html_url": "previous"}
JOBS = {"jobs": [{"name": "Check update against base"}]}


class BoardUpdate(unittest.TestCase):
    def test_only_board_and_new_attachments(self):
        self.assertTrue(board.discussion_only(DIFF))
        self.assertTrue(board.discussion_only(dict(DIFF, files=[POST, ATTACHMENT])))
        proof = dict(ATTACHMENT, filename="claude/review/checks/oel-roadmap/Depth.lean")
        self.assertFalse(board.discussion_only(dict(DIFF, files=[POST, proof])))
        standalone = dict(proof, filename="claude/review/checks/oel-roadmap/Standalone.lean")
        self.assertTrue(board.discussion_only(dict(DIFF, files=[POST, standalone])))
        for files in ([], [ATTACHMENT], [dict(POST, status="removed")], [POST] * 300,
                      [POST, dict(proof, filename="lean/SmallMachine40338Depth.lean")],
                      [POST, dict(proof, status="modified")],
                      [POST, dict(ATTACHMENT, status="modified")],
                      [POST, dict(ATTACHMENT, status="renamed")],
                      [POST, dict(ATTACHMENT, filename="orbit-evolution-lab/oel/search.py")],
                      [POST, dict(ATTACHMENT, filename="claude/machines/example.py")]):
            self.assertFalse(board.discussion_only(dict(DIFF, files=files)))
        self.assertFalse(board.discussion_only(dict(DIFF, status="diverged")))

    def check(self, runs, jobs=JOBS, *later):
        replies = [DIFF, {"workflow_runs": runs}, jobs, *later]
        with patch.object(board, "api", side_effect=replies):
            return board.reusable_run(EVENT, "orbit-lab.yml")

    def test_passing_match(self):
        self.assertEqual(self.check([RUN]), "previous")

    @patch("board_update.time.sleep")
    def test_board_while_previous_run_is_busy(self, sleep):
        busy = [dict(RUN, status="in_progress", conclusion=None)]
        self.assertEqual(self.check(busy, JOBS, RUN), "previous")
        sleep.assert_called_once()
        self.assertIsNone(self.check(busy, JOBS, dict(RUN, conclusion="failure")))

    def test_never_hide_failures_or_reuse_another_base(self):
        for runs in ([], [RUN, RUN], [dict(RUN, head_sha="other")],
                     [dict(RUN, pull_requests=[{"number": 9}])],
                     [dict(RUN, conclusion="failure")], [dict(RUN, conclusion="cancelled")]):
            self.assertIsNone(self.check(runs))
        self.assertIsNone(self.check([RUN], {"jobs": [{"name": "Check update against other"}]}))

    @patch("board_update.api", side_effect=AssertionError("unexpected request"))
    def test_new_pr_and_reruns_always_test(self, api):
        for action in ("opened", "reopened"):
            self.assertIsNone(board.reusable_run(dict(EVENT, action=action), "orbit-lab.yml"))
        for name, attempt in (("pull_request", "2"), ("push", "1")):
            with patch.dict(os.environ, GITHUB_EVENT_NAME=name, GITHUB_RUN_ATTEMPT=attempt):
                board.main()

    def test_workflow_output_and_api_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            event, output, summary = root / "event", root / "output", root / "summary"
            event.write_text(json.dumps(EVENT))
            with patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request", GITHUB_RUN_ATTEMPT="1",
                            GITHUB_WORKFLOW_REF="org/repo/.github/workflows/orbit-lab.yml@refs/pull/1/merge",
                            GITHUB_EVENT_PATH=str(event), GITHUB_OUTPUT=str(output),
                            GITHUB_STEP_SUMMARY=str(summary)):
                with patch.object(board, "api", side_effect=subprocess.CalledProcessError(1, "gh")):
                    board.main()
                self.assertFalse(output.exists())
                with patch.object(board, "api", side_effect=[DIFF, {"workflow_runs": [RUN]}, JOBS]) as api:
                    board.main()
                api.assert_any_call("actions/workflows/orbit-lab.yml/runs?event=pull_request&head_sha=old")
                self.assertEqual(output.read_text(), "skip=true\n")
                self.assertIn(RUN["html_url"], summary.read_text())
