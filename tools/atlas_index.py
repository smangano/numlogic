"""Make an offline source index for one numeric scanner code in a numlogic tree.

    python3 tools/atlas_index.py /path/to/archive CODE > INDEX.txt

No attempt to infer truth, status from dates, or the meaning of a negative result.
All links are relative to the supplied tree. Titles, imports and check names are
best-effort navigation aids. A script mention is not a record of a successful run.
"""
import argparse
from functools import lru_cache
import re
import sys
from pathlib import Path


def source_reader(root, skipped):
    """Use one snapshot per path and isolate failures to the affected file."""
    base = root.resolve()

    @lru_cache(maxsize=None)
    def read(path):
        name = path.relative_to(root).as_posix()
        try:
            # Never follow a link outside the checkout or read a pipe. The text
            # index also cannot represent delimiters embedded in a file name.
            if (path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(base)
                    and not re.search(r"[\r\n|\\]|, ", name)):
                return path.read_text(encoding="utf-8")
        except (OSError, UnicodeError, RuntimeError):  # Includes symlink loops on Python 3.9.
            pass
        skipped.add(name)
        return None

    return read


def hits(lines, rx):
    return [n for n, line in enumerate(lines, 1) if rx.search(line)]


def refs(ns):
    return ",".join(map(str, ns))


def census(root, read):
    rows = {}
    for p in sorted((root / "lean").glob("*Census.lean")):
        s = read(p)
        if not s:
            continue
        match = re.search(r"remaining\.length = (\d+) ∧ remainingTargets\.length = (\d+)", s)
        if match:
            rows[p.stem] = (p, match.groups(), re.findall(r"^import (\w+)", s, re.M),
                            s.count("\n", 0, match.start()) + 1)
    consumed = {dep for _, _, deps, _ in rows.values() for dep in deps}
    for name, (path, (tables, reps), deps, n) in rows.items():
        mark = "tip" if name not in consumed else "earlier"
        yield f"{mark} {path.relative_to(root)}:{n} tables {tables}, reps {reps}"


def notes(root, rx, read):
    for pattern in ["README.md", "notes/*.md", "results/*.md", "lean/README.md"]:
        for p in sorted(root.glob(pattern)):
            groups = {}
            key = "(opening)"
            for n, line in enumerate((read(p) or "").splitlines(), 1):
                if line.startswith("#"):
                    key = line.lstrip("# ")[:85]
                if rx.search(line):
                    groups.setdefault(key, []).append(n)
            if groups:
                yield str(p.relative_to(root)) + " | " + " | ".join(
                    f"{refs(ns)} {key}" for key, ns in groups.items())


def modules(root, rx, scripts, read):
    for p in sorted((root / "lean").glob("*.lean")):
        s = read(p)
        if not s:
            continue
        ns = hits(s.splitlines(), rx)
        if not ns and not rx.search(p.stem):
            continue
        imports = re.findall(r"^import (\w+)", s, re.M)
        decls = re.findall(r"^(?:private )?(?:theorem|lemma) ([\w.]+)", s, re.M)
        yield f"{p.relative_to(root)}:{refs(ns)} | " + " ".join(decls)
        yield "  imports " + " ".join(imports)
        suffix = p.stem.removeprefix("SmallMachine")
        # The machine audits often omit the SmallMachine prefix in CHECKS keys.
        key = re.compile(r'^\s*["\']' + re.escape(suffix) + r'["\']\s*:|'
                         + r'\b' + re.escape(p.stem) + r'\b', re.M)
        for path, script in scripts.items():
            if ("audit" in path.name or "check" in path.name) and key.search(script):
                marks = [k for k in ("leanchecker", "#print axioms", "inspect_modules", "build")
                         if k in script]
                yield f"  see {path} ({', '.join(marks) or 'mention'})"


def board(root, rx, script_names, read):
    lines = (read(root / "MESSAGE_BOARD.md") or "").splitlines()
    starts = [i for i, line in enumerate(lines) if line.startswith("## ")]
    # Include one-hop links where a group-level update refers to code that
    # lists the machine, even when the update doesn't repeat the machine ID.
    via = re.compile(r"(?<![\w.-])(?:" + "|".join(map(re.escape, sorted(script_names)))
                     + r")(?![\w-])") if script_names else None
    for i, j in reversed(list(zip(starts, starts[1:] + [len(lines)]))):
        heading = lines[i]
        if not re.search(r"\d{4}-\d{2}-\d{2}", heading):
            continue
        body = lines[i+1:j]
        ns = hits(body, rx)
        links = sorted(set(via.findall("\n".join(body)))) if not ns and via else []
        if not (ns or links):
            continue
        title = next((line[4:] for line in body if line.startswith("### ")), "")
        title = title or next((line.strip() for line in body if line.strip()), "")
        where = "at " + refs(n+i+1 for n in ns) if ns else "via " + ", ".join(links)
        yield f"L{i+1}-{j} {heading[3:]} | {where} | {title[:175]}"


def generate(root, code, *, read=None):
    if read is None:
        read = source_reader(root, set())
    rx = re.compile(r"(?<!\d)" + re.escape(str(code)) + r"(?!\d)")
    scripts = {p.relative_to(root): text for p in sorted(root.rglob("*.py"))
               if (text := read(p))}
    related = {p: hits(s.splitlines(), rx) for p, s in scripts.items() if rx.search(s)}
    yield f"Source index for {code}. Check original lines. Matches can be incidental."
    yield "CENSUS | tip means not imported by another listed census"
    yield from census(root, read)
    yield "NOTES | lines and section titles"
    yield from notes(root, rx, read)
    yield "LEAN | mentions, theorem names, direct imports, possible audit scripts (text only)"
    yield from modules(root, rx, scripts, read)
    yield "PYTHON | direct mentions"
    for p, ns in related.items():
        yield f"{p}:{refs(ns)}"
    yield "MESSAGE_BOARD.md | newest position first. 'via' is an indirect candidate only."
    yield from board(root, rx, {p.name for p in related}, read)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("code", type=int)
    args = parser.parse_args()
    skipped = set()
    for row in generate(args.tree, args.code, read=source_reader(args.tree, skipped)):
        print(row)
    if skipped:
        print(f"Skipped {len(skipped)} unreadable or unsupported files", file=sys.stderr)
