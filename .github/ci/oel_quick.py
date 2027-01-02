"""Cheap OEL controls on the checked-out tree. Never evaluate a notebook in CI."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote


LAB = Path(__file__).resolve().parents[2] / "orbit-evolution-lab"


def public_files(lab):
    wolfram = lab / "wolfram"
    for folder in (lab, lab / "milestones", wolfram):
        for page in folder.glob("*.md"):
            for link in re.findall(r"\]\(([^\s()]+)\)", page.read_text(encoding="utf-8")):
                path = unquote(link.split("#")[0])
                if path and not re.match(r"^[a-zA-Z]+:", path) and not (folder / path).exists():
                    raise ValueError(f"Broken local link in {page.name}: {link}")
    for notebook in wolfram.glob("*.nb"):
        source = notebook.read_text(encoding="utf-8")
        package = notebook.with_suffix(".wl")
        if "Notebook[" not in source or package.name not in source or not package.is_file():
            raise ValueError(f"Missing notebook or package link: {notebook.name}")


def run(*args):
    subprocess.run([sys.executable, "-B", "-S", *args], cwd=LAB, check=True,
                   env={**os.environ, "PYTHONPATH": "tests"})


def focused(patterns):
    # Only test module names are passed from the router. Fail on empty discovery.
    modules = set()
    for pattern in patterns:
        if not re.fullmatch(r"test_[a-zA-Z0-9_]+\*?", pattern):
            raise ValueError(f"Invalid test group {pattern!r}")
        matches = {path.stem for path in (LAB / "tests").glob(pattern + ".py")}
        if not matches:
            raise ValueError(f"No tests for {pattern}")
        modules.update(matches)
    if not modules:
        raise ValueError("No focused test groups")
    if "test_d220" not in modules:
        modules.add("test_d220.Routing.test_kernel_refutes_corrupted_credits_and_prefix")
    run("-m", "unittest", "-v", *sorted(modules))


if __name__ == "__main__":
    if sys.argv[1:] == ["--focused"]:
        focused(json.loads(os.environ["OEL_TESTS"]))
    else:
        public_files(LAB)
        run("protocol/freeze.py")
        run("d2.py", "--help")
        run("-I", "model_pilot.py", "--check")
        run("-m", "unittest", "-v", "test_discovery.DiscoveryTests.test_protocol",
            "test_d25c.Houdini.test_coverage_and_first_closed_set",
            "test_d218.Credit.test_public_archive_and_types",
            "test_d220.Archive.test_saved_results", "test_d220search", "test_d221search",
            "test_d222search", "test_d222.Archive.test_pinned_evidence", "test_d222b",
            "test_d222c", "test_d222c_archive.Archive.test_frozen_inputs",
            "test_d222c_archive.Archive.test_lean_sources", "test_d222d",
            "test_examiner.Boundary", "test_examsandbox.Policy",
            "test_examprices", "test_examsearch.Protocol", "test_examwarnings.Boundaries",
            "test_examattempt.Limits", "test_exammeter.Metering", "test_examprompts.Prompts",
            "test_examdriver.Driver", "test_examcompletion.Artifacts", "test_examfinders.Protocol",
            "test_examnovel.Protocol", "test_examfeedback.Protocol", "test_exama4.Protocol",
            "test_examhttp.Transport",
            "test_exampilotreport.PilotReport", "test_exampilot.Pilot")
