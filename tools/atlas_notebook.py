"""Turn the pilot's text index into line-addressable records for ResearchAtlas.nb.

    python3 -B tools/atlas_notebook.py CODE [--root TREE] [--revision COMMIT]

Use --revision only for an archive known to match that commit. Otherwise Git
metadata is optional. All titles, markers and excerpts are navigation hints.
"""
import argparse
from collections import defaultdict
from datetime import datetime, timezone
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from . import atlas_index
else:
    import atlas_index


def checkout(root):
    if not (root / ".git").exists():
        return "", []

    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=root,
                                       stderr=subprocess.DEVNULL)
    try:
        head = git("rev-parse", "--verify", "HEAD").decode("ascii").strip()
        status = git("status", "--porcelain=v1", "--no-renames", "-z", "--untracked-files=all")
    except (OSError, subprocess.CalledProcessError, UnicodeError):
        return "", []
    return head, sorted(os.fsdecode(p[3:]) for p in status.split(b"\0") if p)


TIME_FORMAT = "%Y-%m-%d %H:%M"


def posted(heading):
    match = re.search(r"\b(\d{4}-\d\d-\d\d \d\d:\d\d) UTC\b", heading)
    if match:
        try:
            datetime.strptime(match[1], TIME_FORMAT)
            return match[1]
        except ValueError:
            pass
    return ""


def file_times(root, paths, head, dirty):
    """Use one history walk for all clean files. Never date posts by the board file."""
    times = {}
    clean = paths.difference(dirty)
    if head and clean:
        try:
            log = subprocess.check_output([
                "git", "--no-optional-locks", "--literal-pathspecs", "log", "--no-renames",
                "--topo-order", "--no-show-signature", "--format=%ct", "--name-only",
                head, "--", *sorted(clean)], cwd=root, stderr=subprocess.DEVNULL)
            stamp = ""
            for line in os.fsdecode(log).splitlines():
                if line.isascii() and line.isdigit():
                    stamp = datetime.fromtimestamp(int(line), timezone.utc).strftime(TIME_FORMAT)
                elif stamp and line in clean:
                    times.setdefault(line, (stamp, "File commit"))
        except (OSError, ValueError, OverflowError, subprocess.CalledProcessError):
            pass
    for path in paths.difference(times):
        try:
            modified = (root / path).lstat().st_mtime
            times[path] = (datetime.fromtimestamp(modified, timezone.utc).strftime(TIME_FORMAT),
                           "File modified")
        except (OSError, ValueError, OverflowError):
            times[path] = ("", "")
    return times


def numbers(text):
    return [int(n) for n in text.split(",")] if text else []


def note_sections(lines, code_rx):
    """Keep hits in fenced examples with the enclosing Markdown section."""
    title, first, hits, fence = "(opening)", 1, [], None
    for n, text in enumerate(lines, 1):
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})", text)
        if marker:
            run = marker.group(1)
            if fence is None:
                fence = run
            elif run.startswith(fence) and not text[marker.end():].strip():
                fence = None
        elif fence is None and re.match(r"^ {0,3}#{1,6}\s", text):
            if hits:
                yield title, first, n - 1, hits
            title, first, hits = text.lstrip("# "), n, []
        if code_rx.search(text):
            hits.append(n)
    if hits:
        yield title, first, len(lines), hits


def records(root, code, read):
    @lru_cache(maxsize=None)
    def source(path):
        p = root / path
        if (not path or Path(path).is_absolute()
                or ".." in Path(path).parts or "\\" in path or not p.resolve().is_relative_to(root)):
            raise ValueError(f"Invalid source path {path!r}")
        text = read(p)
        if text is None:
            raise ValueError(f"Index referenced an unavailable source: {path!r}")
        return text.splitlines()

    result, runners, scripts = [], defaultdict(list), defaultdict(list)

    def add(kind, path, title, detail, hits, start=None, end=None, via=False):
        first = start if start is not None else (hits[0] if hits else 1)
        last = end if end is not None else (hits[-1] if hits else first)
        if not (1 <= first <= last <= len(source(path)) and all(first <= n <= last for n in hits)):
            raise ValueError(f"Invalid line reference for {path}")
        row = dict(kind=kind, path=path, line=first, end=last, title=title or Path(path).name,
                   detail=detail, via=via, hits=hits, imports=[], audits=[], theorems=[], related=[])
        result.append(row)
        return row

    sections = {"CENSUS", "NOTES", "LEAN", "PYTHON", "MESSAGE_BOARD.md"}
    section = None
    code_rx = re.compile(rf"(?<!\d){code}(?!\d)")
    rows = iter(atlas_index.generate(root, code, read=read))
    next(rows)  # explanatory header
    for row in rows:
        label, _, rest = row.partition(" | ")
        if label in sections:
            section = label
        elif section == "CENSUS":
            mark, path, line, tables, reps = re.fullmatch(
                r"(tip|earlier) (.+):(\d+) tables (\d+), reps (\d+)", row).groups()
            add("Census", path, f"{mark.title()} · {Path(path).stem}",
                f"{tables} tables · {reps} representatives", [int(line)])
        elif section == "NOTES":
            # The text format uses unescaped pipes in headings. Recover section
            # boundaries in selected documents directly, including repeated titles.
            for title, first, last, hits in note_sections(source(label), code_rx):
                add("Notes", label, title, Path(label).name, hits, first, last)
        elif section == "LEAN":
            if row.startswith("  imports "):
                module["imports"] = row.split()[1:]
            elif row.startswith("  see "):
                script, flags = row[6:-1].rsplit(" (", 1)
                module["audits"].append(script)
                runners[script].append((module["title"], flags))
            else:
                path, ns = label.rsplit(":", 1)
                module = add("Lean", path, Path(path).stem,
                             f"{len(rest.split())} theorem and lemma names", numbers(ns))
                module["theorems"] = rest.split()
        elif section == "PYTHON":
            path, ns = row.rsplit(":", 1)
            add("Python", path, Path(path).name, str(Path(path).parent), numbers(ns))
            scripts[Path(path).name].append(path)
        elif section == "MESSAGE_BOARD.md":
            first, last, heading, match, refs, title = re.fullmatch(
                r"L(\d+)-(\d+) (.*?) \| (at|via) (.*?) \| (.*)", row).groups()
            via = match == "via"
            detail = heading + (" · via " + refs if via else "")
            entry = add("Board", section, title, detail, [] if via else numbers(refs),
                        int(first), int(last), via)
            entry["timestamp"] = posted(heading)
            entry["timeSource"] = "Posted" if entry["timestamp"] else ""
            if via:
                # The pilot matches basenames. Retain every candidate when ambiguous.
                entry["related"] = [p for key in refs.split(", ") for p in scripts[key]]

    for path, links in runners.items():
        modules = [name for name, _ in links]
        # Locate both full Lean names and shortened keys in runner check lists.
        keys = "|".join(re.escape(name.removeprefix("SmallMachine")) for name in modules)
        full = "|".join(map(re.escape, modules))
        rx = re.compile(rf"""^\s*['"](?:{keys})['"]\s*:|\b(?:{full})\b""")
        lines = source(path)
        hits = atlas_index.hits(lines, rx)
        helpers = sorted(set(re.findall(r"^(?:from|import) (audit_\w+)\b",
                                        "\n".join(lines), re.M)))
        detail = f"Markers: {links[0][1]}"
        if helpers:
            detail += " · imports " + ", ".join(helpers)
        detail += " · mentions " + ", ".join(modules)
        audit = add("Audit", path, Path(path).name, detail, hits)
        for helper in helpers:
            dep = Path(path).with_name(helper + ".py")
            if (root / dep).is_file() and read(root / dep):
                audit["related"].append(str(dep))
    return result


def document(root, code, revision=None):
    root = root.resolve()
    if code < 0 or not (root / "MESSAGE_BOARD.md").is_file():
        raise ValueError("Expected a nonnegative scanner code and a numlogic tree")
    if revision is not None and not re.fullmatch(r"[0-9a-fA-F]{7,64}", revision):
        raise ValueError("Expected a hexadecimal revision")
    skipped = set()
    rows = records(root, code, atlas_index.source_reader(root, skipped))
    head, dirty = checkout(root) if revision is None else (revision, [])
    paths = {r["path"] for r in rows if r["kind"] != "Board"}
    times = file_times(root, paths, head if revision is None else "", dirty)
    for row in rows:
        if row["kind"] != "Board":
            row["timestamp"], row["timeSource"] = times[row["path"]]
    return dict(schema=1, code=code, revision=head, dirty=dirty,
                skippedFiles=sorted(skipped), records=rows)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("code", type=int)
    cli.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    cli.add_argument("--revision")
    args = cli.parse_args()
    try:
        data = document(args.root, args.code, args.revision)
    except (OSError, ValueError) as error:
        cli.error(str(error))
    json.dump(data, sys.stdout, ensure_ascii=True, separators=(",", ":"))
    print()
