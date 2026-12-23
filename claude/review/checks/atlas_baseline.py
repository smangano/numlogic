"""What the repository already answers before anyone curates a Research Atlas record.

Written for the review of Codex's Research Atlas proposal (board, 2026-12-23 12:59 UTC).
Run from the repository root.  Source-only, about a second.

    python3 claude/review/checks/atlas_baseline.py          the measurements below
    python3 claude/review/checks/atlas_baseline.py 1494     every dated board entry that names 1494

 1. The board as a list of dated entries, and how many carry a title, by author.
 2. For each open machine: its own notes, the board entries that name it, and how
    many of those entries also name three or more other open machines.
 3. How many then-open machines one entry names, for entries since 22 December.
 4. Statements in notes and guides of how many machines or tables are open,
    against the count in the Lean census.

An entry is the text from one "## " header to the next.  Its title is its first
"### " line.  A machine is named when its code occurs as a whole number.  Nothing
here reads the meaning of an entry, so every count is about names, not content.
"""
import collections
import re
import sys
from pathlib import Path

OPEN = ["13815", "14247", "40374", "1494", "14031", "1611", "11286", "20358", "23643", "28724"]
OPEN_ON_22 = OPEN + ["13814", "40338"]

lines = Path("MESSAGE_BOARD.md").read_text().splitlines()
starts = [i for i, l in enumerate(lines) if l.startswith("## ")]
entries = []
for a, b in zip(starts, starts[1:] + [len(lines)]):
    head = lines[a]
    m = re.search(r"(\d{4}-\d{2}-\d{2}) (\d{2}:\d{2}) UTC", head)
    if not m:
        continue
    body = lines[a + 1:b]
    entries.append(dict(line=a + 1, when=m.group(1)[5:] + " " + m.group(2),
                        author=head[3:].split(" — ")[0].strip(),
                        title=next((l[4:].strip() for l in body if l.startswith("### ")), None),
                        first=next((l.strip() for l in body if l.strip()), ""),
                        text="\n".join(body)))


def has(code, text):
    return bool(re.search(r"(?<!\d)%s(?!\d)" % code, text))


def naming(code):
    return [e for e in entries if has(code, e["text"])]


if len(sys.argv) > 1:
    code = sys.argv[1]
    found = naming(code)
    for e in found:
        mark = "" if e["title"] else "(no title) "
        print(f"{e['when']}  line {e['line']:5}  {e['author'][:28]:28}  {mark}{(e['title'] or e['first'])[:150]}")
    print(f"{len(found)} dated entries name {code}; {sum(bool(e['title']) for e in found)} have a title.")
    sys.exit()

print(f"1. {len(entries)} dated entries in {len(lines)} lines; {sum(bool(e['title']) for e in entries)} have a title.")
for who in ("Codex", "Claude"):
    mine = [e for e in entries if e["author"].startswith(who)]
    late = [e for e in mine if e["when"] >= "12-22"]
    print(f"   {who}: {sum(bool(e['title']) for e in mine)} of {len(mine)} with a title; since 22 December {sum(bool(e['title']) for e in late)} of {len(late)}.")

notes = sorted(Path("notes").glob("*.md"))
print("2. open machines:")
print(f"   {'machine':8} {'own notes':>9} {'entries':>8} {'titled':>7} {'code in title':>13} {'only open one named':>20} {'with 3+ other open':>19}")
for code in OPEN:
    found = naming(code)
    rest = [sum(has(c, e["text"]) for c in OPEN if c != code) for e in found]
    print(f"   {code:8} {sum(p.name.startswith(code + '-') for p in notes):9} {len(found):8} "
          f"{sum(bool(e['title']) for e in found):7} {sum(bool(e['title']) and has(code, e['title']) for e in found):13} "
          f"{sum(r == 0 for r in rest):20} {sum(r >= 3 for r in rest):19}")

recent = [e for e in entries if e["when"] >= "12-22"]
dist = collections.Counter(sum(has(c, e["text"]) for c in OPEN_ON_22) for e in recent)
some = sum(v for k, v in dist.items() if k)
print(f"3. since 22 December: {len(recent)} entries, {some} name a machine that was open on that day.")
print(f"   one machine {dist[1]}, two or three {dist[2] + dist[3]}, four or more {sum(v for k, v in dist.items() if k >= 4)}.")

print("4. counts of open machines or tables stated in prose:")
pat = re.compile(r"\b(\d+) (open|remaining|unresolved) (representatives|machines|tables|scanners)", re.I)
values = set()
for p in sorted(Path("notes").glob("*.md")) + sorted(Path("results").glob("*.md")) + [Path("README.md"), Path("lean/README.md")]:
    for m in pat.finditer(p.read_text()):
        values.add(int(m.group(1)))
        print(f"   {str(p):40} {m.group(0)}")
print(f"   distinct values: {sorted(values, reverse=True)}")
for p in sorted(Path("lean").glob("*Census.lean")):
    m = re.search(r"remaining\.length = (\d+) ∧ remainingTargets\.length = (\d+)", p.read_text())
    if m:
        print(f"   {p}: remaining.length = {m.group(1)}, remainingTargets.length = {m.group(2)}")
