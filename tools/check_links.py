#!/usr/bin/env python3
"""List relative Markdown links that do not resolve to a tracked file, directory or heading.

    python3 -B tools/check_links.py [--include-board]

Exit status 1 if any link is broken. MESSAGE_BOARD.md is skipped unless asked for, because it is
append-only and its old entries keep the paths that were correct when they were written.
"""
import posixpath
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]


CACHE = {}


def anchors(path):
    """GitHub's heading anchors for a Markdown file, plus explicit <a name> and id anchors."""
    if path not in CACHE:
        found, seen, fence = set(), {}, False
        text = (ROOT / path).read_text()
        for line in text.splitlines():
            if line.startswith("```"):
                fence = not fence
            m = None if fence else re.match(r"#{1,6} (.+?)\s*$", line)
            if m:
                title = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", m[1])
                slug = re.sub(r"[^\w\- ]", "", title.strip().lower()).replace(" ", "-")
                n = seen.get(slug, 0)
                seen[slug] = n + 1
                found.add(slug if n == 0 else f"{slug}-{n}")
        found.update(a.lower() for a in re.findall(r"<a\s+(?:name|id)=\"([^\"]+)\"", text))
        CACHE[path] = found
    return CACHE[path]


def main():
    files = subprocess.check_output(["git", "ls-files"], cwd=ROOT, text=True).splitlines()
    known = set(files)
    for f in files:
        d = posixpath.dirname(f)
        while d:
            known.add(d)
            d = posixpath.dirname(d)
    broken = total = 0
    for f in files:
        if not f.endswith(".md") or (f == "MESSAGE_BOARD.md" and "--include-board" not in sys.argv):
            continue
        for number, line in enumerate((ROOT / f).read_text().splitlines(), 1):
            for target in re.findall(r"\]\(([^)\s]+)\)", line):
                if re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:", target) or target.startswith(("/", "<")):
                    continue
                path, _, fragment = target.partition("#")
                path = unquote(path)
                total += 1
                resolved = posixpath.normpath(posixpath.join(posixpath.dirname(f), path)) if path else f
                if resolved != "." and resolved not in known:
                    broken += 1
                    print(f"{f}:{number}: {target}")
                elif (fragment and resolved.endswith(".md") and not re.fullmatch(r"L\d+(-L\d+)?", fragment)
                      and unquote(fragment).lower() not in anchors(resolved)):
                    broken += 1
                    print(f"{f}:{number}: {target} (no such heading)")
    print(f"{total} relative links checked, {broken} broken")
    return 1 if broken else 0


if __name__ == "__main__":
    sys.exit(main())
