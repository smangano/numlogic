#!/usr/bin/env python3
"""Split the long README.md into one file per section and leave a short README with a contents list.

    python3 -B tools/split_readme.py [--dry-run]

Where the sections go:

    ### sections under "## Main results"   ->  results/<slug>.md
    ## Mathematica notebooks               ->  notebooks/README.md
    ## Lean modules                        ->  lean/README.md
    ## Exact-arithmetic experiments        ->  experiments/README.md

The README keeps its introduction and the "Main results" summary list. No sentence is rewritten.
Headings are promoted so each new file starts at level 1, relative links are recomputed for the
new location, and every link to a README section, in the README itself or anywhere else in the
repository except the append-only MESSAGE_BOARD.md, is pointed at the section's new file.

Run it on a README that still has the long layout (for example after taking README.md from an
older main). On an already split README it does nothing.
"""
import posixpath
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WHOLE = {"Mathematica notebooks": "notebooks/README.md", "Lean modules": "lean/README.md",
         "Exact-arithmetic experiments": "experiments/README.md"}
SPLIT = "Main results"
REPO_URL = "github.com/smangano/numlogic"
LINK = re.compile(r"(\]\()([^)\s]+)(\))")


def slug(title, seen):
    """GitHub's anchor for a heading."""
    text = re.sub(r"[^\w\- ]", "", title.strip().lower()).replace(" ", "-")
    n = seen.get(text, 0)
    seen[text] = n + 1
    return text if n == 0 else f"{text}-{n}"


def headings(lines):
    fence = False
    for i, line in enumerate(lines):
        if line.startswith("```"):
            fence = not fence
        m = None if fence else re.match(r"(#{1,6}) (.+?)\s*$", line)
        if m:
            yield i, len(m[1]), m[2]


def main():
    dry = "--dry-run" in sys.argv
    readme = (ROOT / "README.md").read_text()
    lines = readme.split("\n")
    heads = list(headings(lines))
    seen = {}
    anchors = [slug(title, seen) for _, _, title in heads]

    # Assign every line to a destination file; None means it stays in the README.
    dest = [None] * len(lines)
    titles = {}
    top = None
    current = None
    for k, (i, level, title) in enumerate(heads):
        end = heads[k + 1][0] if k + 1 < len(heads) else len(lines)
        if level <= 2:
            top = title
            current = WHOLE.get(title) if level == 2 else None
            if current:
                titles[current] = (title, level)
        elif level == 3 and top == SPLIT:
            current = "results/" + anchors[k] + ".md"
            titles[current] = (title, level)
        for j in range(i, end):
            dest[j] = current
    files = [f for f in dict.fromkeys(dest) if f]
    if not files:
        print("README.md has no sections to split.")
        return

    # Where each old README anchor lives now: (file, anchor inside that file or "").
    target = {}
    per_file = {}
    for k, (i, level, title) in enumerate(heads):
        f = dest[i]
        if f is None:
            target[anchors[k]] = ("README.md", anchors[k])
        elif titles[f][0] == title and level == titles[f][1] and f not in per_file:
            per_file[f] = {}
            slug(title, per_file[f])
            target[anchors[k]] = (f, "")
        else:
            target[anchors[k]] = (f, slug(title, per_file[f]))

    missing = []

    def relink(link, here, was="README.md"):
        """Rewrite one link target found in text that used to live in `was` and now lives in `here`."""
        if re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:", link) or link.startswith(("/", "<")):
            return link
        path, sep, fragment = link.partition("#")
        base = posixpath.dirname(was)
        resolved = posixpath.normpath(posixpath.join(base, path)) if path else was
        if resolved == "README.md" and fragment and not re.fullmatch(r"L\d+(-L\d+)?", fragment):
            if fragment not in target:
                missing.append((was, link))
                return link
            resolved, fragment = target[fragment]
        elif here == was:
            return link
        if resolved == here:
            return "#" + fragment if fragment else posixpath.basename(here)
        rel = posixpath.relpath(resolved, posixpath.dirname(here) or ".")
        if path.endswith("/"):
            rel += "/"
        return rel + ("#" + fragment if fragment else "")

    out = {f: [] for f in files}
    kept = []
    fence = False
    for i, line in enumerate(lines):
        f = dest[i]
        here = f or "README.md"
        if line.startswith("```"):
            fence = not fence
        if not fence:
            line = LINK.sub(lambda m: m[1] + relink(m[2], here) + m[3], line)
            if f and re.match(r"#{2,6} ", line):
                line = line[titles[f][1] - 1:]
        (out[f] if f else kept).append(line)

    # Contents list in place of the removed sections.
    while kept and not kept[-1].strip():
        kept.pop()
    kept += ["", "## Contents", "",
             "Each section of the former long README is now its own file. [LAYOUT.md](LAYOUT.md) describes the folders.",
             "", "**Results in detail**", ""]
    kept += [f"- [{titles[f][0]}]({f})" for f in files if f.startswith("results/")]
    kept += ["", "**Reference**", ""]
    kept += [f"- [{titles[f][0]}]({f})" for f in files if not f.startswith("results/")]
    kept += ["- [Research notes](notes/) and [conversation transcripts](notes/transcripts/conversation-transcript.md)",
             "- [Message board](MESSAGE_BOARD.md) · [Prior art](PRIOR_ART.md) · [Research rules](AGENTS.md)", ""]

    # Links to README sections from the rest of the repository.
    others = {}
    tracked = subprocess.check_output(["git", "ls-files"], cwd=ROOT, text=True).splitlines()
    for f in tracked:
        if f in ("README.md", "MESSAGE_BOARD.md") or f.startswith("tools/"):
            continue
        if not f.endswith((".md", ".tex")):
            continue
        text = (ROOT / f).read_text()
        new = LINK.sub(lambda m: m[1] + relink(m[2], f, f) + m[3], text) if f.endswith(".md") else text

        def url(m):
            if m[2] not in target or target[m[2]][0] == "README.md":
                return m[0]
            file, fragment = target[m[2]]
            return m[1] + file + ("#" + fragment if fragment else "")
        new = re.sub(r"(" + re.escape(REPO_URL) + r"/blob/main/)README\.md#([\w-]+)", url, new)
        if new != text:
            others[f] = new

    clash = [f for f in files if (ROOT / f).exists()]
    if clash:
        raise SystemExit("Already exists: " + ", ".join(clash))
    print(f"README.md: {len(readme):,} -> {len(chr(10).join(kept)):,} characters; {len(files)} new files; "
          f"{len(others)} other files with README links updated; {len(missing)} links to unknown README anchors")
    for was, link in missing:
        print("  unknown anchor:", was, link)
    if dry:
        return
    for f, body in out.items():
        while body and not body[-1].strip():
            body.pop()
        path = ROOT / f
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(body) + "\n")
    (ROOT / "README.md").write_text("\n".join(kept))
    for f, text in others.items():
        (ROOT / f).write_text(text)
    subprocess.run(["git", "add", "-A"], cwd=ROOT, check=True)


if __name__ == "__main__":
    sys.exit(main())
