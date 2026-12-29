"""Verify the released fixture against the pre-pilot custody commitment.

Run with python3 -I -B verify_fixture.py in a repository with the two
historical commits. No graph or search inputs are read. The original
groupings-1494/custody/verify.py separately rechecks the free-model CNFs.
"""

import argparse
import ast
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
HISTORY = "374c49e644314cd7ca38fc5459ad5814b36bd6a3"
CHECKS = "claude/review/checks/structure-1494/"
CUSTODY = "d6b1b16fcb46f9befae342e395a5a0524d860ec4"
SEAL = "orbit-evolution-lab/experiments/groupings-1494/custody/SHA256"


def pinned(repo, rev, path, oid):
    data = subprocess.check_output(
        ["git", "--no-replace-objects", "cat-file", "blob", f"{rev}:{path}"],
        cwd=repo, env=dict(os.environ, GIT_NO_LAZY_FETCH="1"),
    )
    if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != oid:
        raise ValueError(f"Unexpected Git object for {path}")
    return data.decode("utf-8")


def canonical(rows):
    return (json.dumps(rows, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")


def reconstruct(repo):
    seal = pinned(repo, CUSTODY, SEAL, "88ac85a2480e3ae6b79e0639e664464877496cbf")
    log = pinned(repo, HISTORY, CHECKS + "cegar-1494.log",
                 "0be5a259d1ca5dbb1110a1bf561278fcc647b15f")
    checker = pinned(repo, HISTORY, CHECKS + "cegar_check.py",
                     "215abc14cfb47eb82556d046c7be964eb53fc6e9")
    note = pinned(repo, HISTORY, "notes/1494-speed.md",
                  "0ab457e765eed6f08d86867b691b269d3351e621")

    # Read the literal in cegar_check.py:22 without executing historical code.
    keep, = (ast.literal_eval(n.value) for n in ast.parse(checker).body
             if isinstance(n, ast.Assign) and any(
                 isinstance(t, ast.Name) and t.id == "KEEP" for t in n.targets))
    records = []
    for line in log.splitlines():
        fields = line.split()
        if fields[:1] != ["forbid"]:
            continue
        _, word = fields
        if not re.fullmatch("[GS]+", word):
            raise ValueError("Malformed move word")

        # cegar_check.py:25-30,43-53. The fixed cut means no bit is
        # dropped above it. Include both the empty and full prefixes.
        shifts = (2 if move == "G" else -1 for move in word)
        kept = keep - min(itertools.accumulate(shifts, initial=0))
        # notes/1494-speed.md §1, Lemma 1. This is a starting guard only.
        records.append([word, kept + len(word)])

    # The uniform bound in §6, Theorem 3 summarizes individual guards.
    section = note.split("## 6.", 1)[1].split("## 7.", 1)[0]
    stated, = re.findall(r"(\d+) refuted words, the longest of (\d+) ticks, \$W = (\d+)\$", section)
    actual = len(records), max(len(w) for w, _ in records), max(f for _, f in records)
    if len(records) != 91 or actual != tuple(map(int, stated)):
        raise ValueError("Record list disagrees with the historical note")
    digest = hashlib.sha256(canonical(records)).hexdigest()
    if digest + "\n" != seal:
        raise ValueError("Record list disagrees with the pre-pilot commitment")

    # IDs reflect source order. Never collapse repeated entries.
    fixture = [{"id": i, "word": w, "min_width": f}
               for i, (w, f) in enumerate(records, 1)]
    return canonical(fixture), digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", nargs="?", type=Path, default=HERE / "fixture.json")
    parser.add_argument("--repo", type=Path, default=HERE, help="directory in the Git checkout")
    parser.add_argument("--write", action="store_true", help="create a new fixture without overwriting")
    args = parser.parse_args()
    expected, digest = reconstruct(args.repo)
    if args.write:
        with args.fixture.open("xb") as stream:
            stream.write(expected)
    if args.fixture.read_bytes() != expected:
        raise SystemExit("Fixture differs from the sealed records or their canonical encoding.")
    print("Verified custody SHA256", digest)


if __name__ == "__main__":
    main()
