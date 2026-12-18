#!/usr/bin/env python3
"""Move the repository into its organized layout and update every path that refers to a moved file.

    python3 -B tools/reorganize.py            # move files and rewrite paths
    python3 -B tools/reorganize.py --dry-run  # report what would change

Layout produced (MESSAGE_BOARD.md, README.md and lean-toolchain stay at the root):

    lean/          Lean modules that were at the root. Module names and imports do not change.
    notebooks/     Mathematica notebooks and CollatzBinary.wl
    experiments/   root-level Python, Wolfram, C++ and CSV experiment files
    notes/         research notes that were paper/*.md; conversation transcripts in notes/transcripts/
    claude/<name>/ the former claude-<name>/ directories
    paper/         paper sources, figures, and their build and check scripts
    mathlib/ output/ tools/   unchanged

The script only moves files and edits paths. It is meant to be run on a clean checkout of
main, so the branch can be rebuilt from the newest main instead of merged by hand:

    git checkout -B <branch> origin/main
    git checkout <old-branch-tip> -- tools LAYOUT.md
    python3 -B tools/reorganize.py && python3 -B tools/check_links.py

It can also be run again later to sweep up files newly added at the root. MESSAGE_BOARD.md is
append-only and is never edited, so links in old board entries keep their original paths.
"""
import argparse
import os
import posixpath
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
CLAUDE = ("boolean", "fourier", "lenses", "machines", "recombine", "review", "studio")
KEEP_AT_ROOT = {"README.md", "MESSAGE_BOARD.md", "PRIOR_ART.md", "AGENTS.md", "LAYOUT.md", "lean-toolchain", ".gitignore"}
ROOT_DIRS = {".lean": "lean", ".nb": "notebooks", ".wl": "notebooks", ".py": "experiments",
             ".wls": "experiments", ".cpp": "experiments", ".c": "experiments", ".csv": "experiments"}
NEVER_EDIT = {"MESSAGE_BOARD.md"}
TEXT = {".md", ".py", ".sh", ".tex", ".lean", ".wls", ".wl", ".tsv"}
REPO_URL = "github.com/smangano/numlogic"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def new_path(path):
    """Where a tracked path (file or directory, repository-relative) lives in the new layout."""
    head, _, rest = path.partition("/")
    if head.startswith("claude-") and head[7:] in CLAUDE:
        return "claude/" + head[7:] + ("/" + rest if rest else "")
    if head == "paper" and "/" not in rest and rest.endswith(".md"):
        return ("notes/transcripts/" if rest.startswith("conversation-transcript") else "notes/") + rest
    if not rest and path not in KEEP_AT_ROOT:
        folder = ROOT_DIRS.get(posixpath.splitext(path)[1])
        if folder:
            return folder + "/" + path
    return path


class Rewriter:
    def __init__(self, files):
        self.files = set(files)
        self.dirs = {posixpath.dirname(f) for f in files}
        for d in list(self.dirs):
            while d:
                self.dirs.add(d)
                d = posixpath.dirname(d)
        self.dirs.discard("")
        self.moved_scripts = sorted(f for f in files if "/" not in f and new_path(f).startswith("experiments/"))
        self.unresolved = []

    # ---- links -----------------------------------------------------------------------------
    def relink(self, old, target):
        """Rewrite one relative link target found in the file at old path `old`."""
        if re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:", target) or target.startswith(("#", "/", "<")):
            return target
        path, sep, fragment = target.partition("#")
        if not path:
            return target
        resolved = posixpath.normpath(posixpath.join(posixpath.dirname(old), unquote(path)))
        if resolved == ".":
            return target
        moved = new_path(resolved)
        if resolved not in self.files and resolved not in self.dirs:
            # A link written against the old layout after the move, e.g. merged in from main.
            if moved == resolved or (moved not in self.files and moved not in self.dirs):
                self.unresolved.append((old, target))
                return target
            return posixpath.relpath(moved, posixpath.dirname(old) or ".") + ("/" if path.endswith("/") else "") + sep + fragment
        here = posixpath.dirname(new_path(old))
        if moved == resolved and here == posixpath.dirname(old):
            return target
        rel = posixpath.relpath(moved, here or ".")
        if path.endswith("/"):
            rel += "/"
        return rel + sep + fragment

    def markdown(self, old, text):
        return re.sub(r"(\]\()([^)\s]+)(\))", lambda m: m[1] + self.relink(old, m[2]) + m[3], text)

    def urls(self, text):
        def fix(m):
            path = m[2]
            return m[1] + (new_path(path) if path in self.files or path in self.dirs else path)
        return re.sub(r"(" + re.escape(REPO_URL) + r"/(?:blob|tree|raw)/main/)([^\s)#>\"'}?]+)", fix, text)

    # ---- prose and commands ----------------------------------------------------------------
    def commands(self, text):
        """`python3 -B Foo.py` and `wolframscript -file Foo.wls`, run from the repository root."""
        names = "|".join(re.escape(n) for n in self.moved_scripts)
        if self.moved_scripts:
            text = re.sub(r"((?:python3?(?:\s+-[A-Za-z]+)*|wolframscript\s+-file)\s+)(" + names + r")(?![\w.-])",
                          r"\1experiments/\2", text)
        # `generator.py --lean > Module.lean` writes into lean/.
        return re.sub(r"(>\s*)([A-Z]\w*\.lean)\b",
                      lambda m: m[1] + ("lean/" if m[2] in self.files else "") + m[2], text)

    def note_paths(self, text):
        """Plain mentions of `paper/<note>.md`, as in docstrings and prose."""
        def fix(m):
            old = "paper/" + m[1]
            new = new_path(old)
            return new if old in self.files or new in self.files else m[0]
        return re.sub(r"(?<![\w/.-])paper/([A-Za-z0-9-]+\.md)\b", fix, text)

    def claude_dirs(self, old, text):
        names = "|".join(CLAUDE)
        if old.startswith("claude-") and not old.endswith(".md"):
            # A path that climbs to the repository root must climb one level further now.
            text = re.sub(r"((?:\.\./)+)claude-(" + names + r")\b", r"../\1claude/\2", text)
        return re.sub(r"(?<![\w/.])claude-(" + names + r")\b", r"claude/\1", text)

    # ---- scripts ---------------------------------------------------------------------------
    def python(self, old, text):
        new = new_path(old)
        deeper = new.count("/") - old.count("/")
        if deeper:
            def depth(m):
                expr = m[2]
                expr = re.sub(r"\.parents\[(\d+)\]", lambda k: ".parents[%d]" % (int(k[1]) + deeper), expr)
                expr = re.sub(r"((?:\.parent)+)\b(?!s)",
                              lambda k: ".parents[%d]" % (k[1].count(".parent") - 1 + deeper), expr)
                return m[1] + expr
            text = re.sub(r"(?m)^((?:ROOT|root)\s*=\s*)(.*(?:__file__|HERE).*)$", depth, text)
        before = text
        # Lean sources named through ROOT.
        text = re.sub(r"\bROOT / \(((?:[^()\n]|\([^()\n]*\))*\.lean[\"'])\)", r"LEAN / (\1)", text)
        text = re.sub(r"\bROOT / (f?[\"'][A-Z][^\"'/\n]*\.lean[\"'])", r"LEAN / \1", text)
        # `lean` processes that are handed a bare module file name run inside lean/.
        def lean_call(m):
            call = m[0]
            if ".lean" in call or "source.name" in call or "*args" in call:
                call = call.replace("cwd=ROOT", "cwd=LEAN")
            return call
        text = re.sub(r"subprocess\.\w+\(\[\s*[\"']?lean[\"']?,(?:(?!subprocess\.)[\s\S]){0,400}?cwd=ROOT", lean_call, text)
        if text != before or re.search(r"\bLEAN\b", text):
            if "LEAN" in text and not re.search(r"(?m)^LEAN\s*=", text) and re.search(r"(?m)^ROOT\s*=", text):
                text = re.sub(r"(?m)^(ROOT\s*=.*)$", r'\1\nLEAN = ROOT / "lean"', text, count=1)
            text = re.sub(r"(from audit_alternative import (?!.*\bLEAN\b)[^\n]*\bROOT\b[^\n]*)", r"\1, LEAN", text)
        return text


# Edits that no general rule covers. Each is (old path, old text, new text) and must apply exactly once,
# unless the new text is already present. A failure here means the file changed on main: update the entry.
PATCHES = [
    ("CollatzColumnBalance.py", "Path(__file__).parent / 'claude-studio/seeds/minimal-seeds.csv'",
     "Path(__file__).resolve().parents[1] / 'claude/studio/seeds/minimal-seeds.csv'"),
    ("SmallMachineRankAudit.py", "build(ROOT, MODULES,", "build(LEAN, MODULES,"),
    ("SmallMachineUProgressAudit.py", "shutil.copyfile(ROOT / source, out / source)",
     "shutil.copyfile(LEAN / source, out / source)"),
    ("claude-machines/switch_cover.py", 'OUT = HERE.parent / "SmallMachineLoopData.lean"',
     'OUT = HERE.parents[1] / "lean" / "SmallMachineLoopData.lean"'),
    ("claude-machines/rebuild/replay.py",
     '(Path(__file__).resolve().parent.parent.parent / "SmallMachineOriginal.lean")',
     '(Path(__file__).resolve().parents[3] / "lean" / "SmallMachineOriginal.lean")'),
    ("claude-machines/rebuild/replay.py",
     '(Path(__file__).resolve().parent.parent.parent / "SmallMachineSharedLoop.lean")',
     '(Path(__file__).resolve().parents[3] / "lean" / "SmallMachineSharedLoop.lean")'),
    ("claude-review/lean/build.sh", 'cd "$REPO" || exit 1', 'cd "$REPO/lean" || exit 1'),
    ("paper/check-independent-heads.py", "shutil.copyfile(ROOT / path.name, path)",
     "shutil.copyfile(LEAN / path.name, path)"),
    ("paper/check-inverse-blocks.py", "shutil.copyfile(ROOT / path.name, path)",
     "shutil.copyfile(LEAN / path.name, path)"),
    ("paper/check-head-transfer.py", "origin = TRANSFER if mod in targets else ROOT",
     "origin = TRANSFER if mod in targets else LEAN"),
    ("paper/mazur-audit/check-local.sh", 'lean -R "$repo" -o "$objects/$module.olean" "$repo/$module.lean"',
     'lean -R "$repo/lean" -o "$objects/$module.olean" "$repo/lean/$module.lean"'),
    ("paper/build-ranking-notebook.wls", 'FileNameJoin[{DirectoryName[base], "CollatzSynchronousRankings.nb"}]',
     'FileNameJoin[{DirectoryName[base], "notebooks", "CollatzSynchronousRankings.nb"}]'),
    ("paper/pa-machines.tex", "numlogic/blob/main/#1.lean}", "numlogic/blob/main/lean/#1.lean}"),
    ("claude-review/HANDOFF.md", "`lean -o <out>/<Module>.olean <Module>.lean` in dependency order",
     "`lean -o <out>/<Module>.olean <Module>.lean` from inside `lean/`, in dependency order"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()
    if git("status", "--porcelain", "--untracked-files=no").strip() and not args.dry_run:
        raise SystemExit("Commit or stash tracked changes first.")
    files = git("ls-files").splitlines()
    rewriter = Rewriter(files)
    moves = [(f, new_path(f)) for f in files if new_path(f) != f]
    clash = {n for _, n in moves} & set(files)
    if clash:
        raise SystemExit("Destination already exists: " + ", ".join(sorted(clash)[:5]))

    patched = {}
    for old, find, replace in PATCHES:
        current = old if old in rewriter.files else new_path(old)
        if current not in rewriter.files:
            raise SystemExit(f"Patch target is missing: {old}")
        text = patched.get(current) or (ROOT / current).read_text()
        if replace in text:
            continue
        if text.count(find) != 1:
            raise SystemExit(f"Patch for {old} does not apply exactly once: {find!r}")
        patched[current] = text.replace(find, replace)

    edits = {}
    for old in files:
        suffix = posixpath.splitext(old)[1]
        if old in NEVER_EDIT or suffix not in TEXT or old.startswith("tools/"):
            continue
        original = (ROOT / old).read_text()
        text = patched.get(old, original)
        if suffix == ".md":
            text = rewriter.markdown(old, text)
        text = rewriter.urls(text)
        if suffix in {".md", ".py", ".tex", ".wls", ".sh"}:
            text = rewriter.commands(text)
        text = rewriter.note_paths(text)
        text = rewriter.claude_dirs(old, text)
        if suffix == ".py":
            text = rewriter.python(old, text)
        if text != original:
            edits[old] = text

    print(f"{len(moves)} files to move, {len(edits)} files with path edits, "
          f"{len(rewriter.unresolved)} relative links that were already unresolved")
    if args.dry_run:
        for old, target in rewriter.unresolved:
            print("  unresolved before the move:", old, "->", target)
        return
    for folder in sorted({posixpath.dirname(n) for _, n in moves}):
        (ROOT / folder).mkdir(parents=True, exist_ok=True)
    for start in range(0, len(moves), 200):
        for old, new in moves[start:start + 200]:
            os.replace(ROOT / old, ROOT / new)
    for old, text in edits.items():
        (ROOT / new_path(old)).write_text(text)
    for name in CLAUDE:
        folder = ROOT / ("claude-" + name)
        if folder.is_dir():
            for sub in sorted((p for p in folder.rglob("*") if p.is_dir()), reverse=True):
                if not any(sub.iterdir()):
                    sub.rmdir()
            if not any(folder.iterdir()):
                folder.rmdir()
    subprocess.run(["git", "add", "-A"], cwd=ROOT, check=True)
    print("Done. Review with `git status --short | cut -c1-2 | sort | uniq -c`, then run tools/check_links.py.")


if __name__ == "__main__":
    sys.exit(main())
