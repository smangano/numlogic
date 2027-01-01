"""Route OEL checks conservatively. Only explicitly safe changes get a shorter run."""

import json
import os
from pathlib import Path
import re
import subprocess

from board_update import api, reusable_run


WORKFLOW = "orbit-evolution-lab.yml"
LAB = "orbit-evolution-lab/"
# These produce candidates. The shared scanner, certificate validators, Lean
# bridges, frozen inputs, CLI and any unclassified lab code ALWAYS get full CI.
SEARCH_TESTS = {
    "oel/d27search.py": "test_d27*",
    "oel/grouping_search.py": "test_grouping_*",
    "oel/rank_search.py": "test_rank_search",
}
SHARED = (
    ".github/ci/", ".github/workflows/oel-", ".github/workflows/orbit-evolution-lab",
    "lean/", "mathlib/", "lean-toolchain", "lakefile.", "lake-manifest.json", "orbit-lab/orbitlab/",
    "claude/review/checks/oel-d25b/results-test.txt", "claude/review/checks/oel-roadmap/Depth.lean",
    "claude/review/checks/oel-compiler-feedback/",
    "claude/review/checks/oel-d222b/Exact.lean", "claude/review/checks/oel-examiner/rule.json",
    "claude/review/checks/structure-1494/", "claude/review/checks/ghost-colours/",
)


def classify(files):
    """Return the highest level required by any path and any affected test groups."""
    docs, tests = False, set()
    for change in files:
        path = change["filename"]
        status = change["status"]
        if status not in ("added", "modified", "removed") or change.get("previous_filename"):
            return "full", set()
        if path.startswith(SHARED) or ("/" not in path and path.endswith(".lean")):
            return "full", set()
        if not path.startswith(LAB):
            continue
        name = path[len(LAB):]
        if (re.fullmatch(r"(?:milestones/|wolfram/)?[^/]+\.md", name)
                and not name.lower().endswith("protocol.md")):
            docs = True
        elif re.fullmatch(r"wolfram/[^/]+\.(nb|wl|wls|png)", name) and status != "removed":
            docs = True
        elif status != "removed" and (search := re.fullmatch(r"oel/(d2[2-9][0-9])search\.py", name)):
            # D2.20+ candidate-only search modules require matching tests.
            tests.add(f"test_{search[1]}*")
        elif status != "removed" and name in SEARCH_TESTS:
            tests.add(SEARCH_TESTS[name])
        elif status != "removed" and re.fullmatch(r"tests/test_[a-zA-Z0-9_]+\.py", name):
            tests.add(Path(name).stem)
        else:
            return "full", set()
    if tests:
        return "quick", tests
    return ("docs" if docs else "skip"), set()


def compare(before, after, *, pr=False):
    if before == after:
        return "skip", set()
    diff = api(f"compare/{before}...{after}?per_page=1")
    files = diff["files"]
    # GitHub returns at most 300 files on page one. Force pushes to main
    # require a two-sided comparison, so never narrow those runs.
    if not files or len(files) >= 300 or (not pr and diff["status"] != "ahead"):
        return "full", set()
    return classify(files)


def route(event_name, event, sha, attempt):
    if event_name == "workflow_dispatch" or attempt != "1":
        return "full", set(), "Manual run or retry"
    if event_name == "schedule":
        # A successful no-op night is a valid baseline too. A failed run is not.
        runs = api(f"actions/workflows/{WORKFLOW}/runs?event=schedule&status=success&per_page=1")
        if not runs["workflow_runs"]:
            return "full", set(), "First scheduled verification"
        mode, _ = compare(runs["workflow_runs"][0]["head_sha"], sha)
        if mode in ("quick", "full"):
            return "full", set(), "Code or evidence changed since the last successful night"
        return "skip", set(), "No relevant code changes since the last successful night"
    if event_name == "push":
        mode, tests = compare(event["before"], event["after"])
        return mode, tests, "Changes pushed to main"
    if event_name != "pull_request":
        return "full", set(), "Unknown event"

    pr = event["pull_request"]
    if any(label["name"] == "full-ci" for label in pr["labels"]):
        return "full", set(), "Requested by full-ci label"
    # Reuse requires a successful previous run on this PR and this exact base.
    # A normal change is always assessed against the entire PR, never just HEAD^.
    previous = reusable_run(event, WORKFLOW)
    if previous:
        return "skip", set(), f"Board update. Reusing [passing checks]({previous})"
    mode, tests = compare(pr["base"]["sha"], pr["head"]["sha"], pr=True)
    return mode, tests, "Cumulative pull request changes"


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    name, attempt = os.environ["GITHUB_EVENT_NAME"], os.environ["GITHUB_RUN_ATTEMPT"]
    group = os.environ["GITHUB_RUN_ID"]
    try:
        mode, tests, reason = route(name, event, os.environ["GITHUB_SHA"], attempt)
        if name == "pull_request" and attempt == "1" and mode != "skip":
            # Board reuse can wait on a previous suite. An older event that wakes
            # late must never cancel the newer head's checks.
            current = api(f"pulls/{event['number']}")
            if current["head"]["sha"] == event["pull_request"]["head"]["sha"]:
                group = f"pr-{event['number']}"
    except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as error:
        mode, tests, reason = "full", set(), f"Failed to verify changes ({type(error).__name__})"
    note = f"**OEL CI · {mode}** — {reason}."
    print(note)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
        print(note, file=summary)
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print(f"mode={mode}", f"tests={json.dumps(sorted(tests))}", f"group={group}", sep="\n", file=out)


if __name__ == "__main__":
    main()
