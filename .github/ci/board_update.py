"""Reuse passing PR checks for message-board pushes. Run the suite on uncertainty."""

import json
import os
from pathlib import Path
import re
import subprocess
import time


def api(path):
    result = subprocess.run(
        ["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"],
        check=True, stdout=subprocess.PIPE, timeout=30,
    )
    return json.loads(result.stdout)


def discussion_only(diff):
    # Compare lists at most 300 files. Never trust a possibly truncated list.
    files = diff["files"]
    if diff["status"] != "ahead" or not 0 < len(files) < 300:
        return False
    board = False
    for change in files:
        if change["filename"] == "MESSAGE_BOARD.md" and change["status"] == "modified":
            board = True
        # Claude often attaches new standalone checks to the same board post.
        # Existing files can be test fixtures. Never skip edits to them.
        elif change["filename"] == "claude/review/checks/oel-roadmap/Depth.lean":
            # The D2.21 proof now imports this file.
            return False
        elif change["status"] != "added" or not re.fullmatch(
            r"claude/review/checks/oel-[a-z0-9-]+/[\w-]+\.(lean|py|txt)", change["filename"]
        ):
            return False
    return board


def reusable_run(event, workflow):
    if event.get("action") != "synchronize":
        return None
    before, after = event["before"], event["after"]
    pr = event["pull_request"]
    if after != pr["head"]["sha"] or not discussion_only(api(f"compare/{before}...{after}?per_page=1")):
        return None

    # An immediate board post can arrive while the original suite is running.
    # Wait on one cheap runner instead of launching a duplicate suite.
    runs = api(f"actions/workflows/{workflow}/runs?event=pull_request&head_sha={before}")
    matches = [r for r in runs["workflow_runs"] if r["head_sha"] == before
               and any(p["number"] == event["number"] for p in r["pull_requests"])]
    if len(matches) != 1:
        return None
    run = matches[0]
    # PR metadata can move after the run. The job name records the actual base.
    marker = f"Check update against {pr['base']['sha']}"
    jobs = api(f"actions/runs/{run['id']}/jobs")
    if not any(job["name"] == marker for job in jobs["jobs"]):
        return None
    deadline = time.monotonic() + 50 * 60
    if run["status"] != "completed":
        print(f"Waiting for {run['html_url']}", flush=True)
    while run["status"] != "completed" and time.monotonic() < deadline:
        time.sleep(30)
        run = api(f"actions/runs/{run['id']}")
    if run["status"] == "completed" and run["conclusion"] == "success":
        return run["html_url"]
    return None


def main():
    if os.environ["GITHUB_EVENT_NAME"] != "pull_request" or os.environ["GITHUB_RUN_ATTEMPT"] != "1":
        return
    try:
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        workflow = Path(os.environ["GITHUB_WORKFLOW_REF"].split("@")[0]).name
        url = reusable_run(event, workflow)
    except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"Could not verify the previous checks ({type(error).__name__}). Running tests.")
        return
    if url:
        note = f"Message board update. Reusing [passing checks]({url}) on the same base."
        print(note)
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
            print(note, file=summary)
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("skip=true", file=output)
    else:
        print("Running the full suite.")


if __name__ == "__main__":
    main()
