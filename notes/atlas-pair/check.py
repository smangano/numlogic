"""Recreate the two pilot supplements and check all retrieval logs, offline.

Run python3 -B notes/atlas-pair/check.py in a Git checkout. Requires the
source commit and the tools from PR 56. See reproduce.md for a shallow clone.
"""
from collections import Counter
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = "40e86cf49f902dbe0de6776f601df9f08ab65833"
TOOLS = "f8051714f777d44cecfd1d83f9d9057ee98d4880"
EXPECTED = {
    13815: "f2c020c7b6a5aa37eb8c83bd31aeb9f79d3e6b9616031011cb4f5f2a747ba903",
    40374: "cea6589e609b89b487cf83c371ee977dc57f21d31d5ddd485202062a6a1bb72c",
}
ASSIGNMENT = {
    "r1": (13815, False), "r2": (13815, True),
    "r3": (40374, True), "r4": (40374, False),
    "r5": (13815, True), "r6": (13815, False),
    "r7": (40374, False), "r8": (40374, True),
}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def tool(tmp, name, digest):
    local = ROOT / "tools" / name
    data = local.read_bytes() if local.is_file() else b""
    if sha256(data).hexdigest() != digest:
        data = git("show", f"{TOOLS}:tools/{name}")
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Tool differs from the pilot: {name}")
    path = tmp / name
    path.write_bytes(data)
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check(reader, paths, label, indexed):
    rows = (HERE / "readers" / (label + ".jsonl")).read_text().splitlines()
    if not 0 < len(rows) <= reader.MAX_OPS:
        raise ValueError(f"{label}: unexpected operation count")
    opened, counts, left = set(), Counter(), reader.TOTAL
    for i, line in enumerate(rows, 1):
        query = SimpleNamespace(**json.loads(line))
        if query.op not in ("read", "files", "search") or left <= 0:
            raise ValueError(f"{label}:{i} invalid retrieval")
        budget = min(reader.PER_READ, max(query.n, 1), left)
        text = ""
        try:
            for item in reader.lines(paths, query):
                text += item + "\n"
                if len(text) >= budget:
                    break
        except re.error as err:
            text = f"Regex error: {err}"
        actual = len((text or "(no hits)")[:budget])
        if actual != query.chars:
            raise ValueError(f"{label}:{i} expected {query.chars} chars, got {actual}")
        left -= actual
        counts[query.op] += 1
        if query.op == "read" and query.value in paths:
            opened.add(query.value)
    if ("INDEX.txt" in opened) != indexed:
        raise ValueError(f"{label}: unexpected supplement usage")
    print(label, len(rows), "ops", reader.TOTAL - left, "chars",
          len(opened), "files", dict(counts))
    return len(rows)


def main(tmp):
    generator = tool(tmp, "atlas_index.py",
                     "1a07780d5f01c5501189bd655da7b432674b2c2d0d93b65644588476abc747e9")
    reader = tool(tmp, "atlas_reader.py",
                  "08c557c4182be6503d97f41bfc47e63181198290371719c4bfc9ec7318f345e1")
    source = tmp / "source"
    source.mkdir()
    subprocess.run(["tar", "-x", "-C", source], input=git("archive", SOURCE), check=True)
    paths = {p.relative_to(source).as_posix(): p for p in sorted(source.rglob("*"))
             if p.is_file() and not p.is_symlink()}
    supplements = {}
    entries = []
    for code, digest in EXPECTED.items():
        rows = list(generator.generate(source, code))
        index = tmp / f"{code}.txt"
        index.write_text("\n".join(rows) + "\n")
        if sha256(index.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{code}: regenerated supplement differs")
        if [row.rstrip() for row in rows] != (HERE / f"{code}.txt").read_text().splitlines():
            raise ValueError(f"{code}: preview differs")
        entries.append({row.split()[0] for row in rows if re.match(r"^L\d+-\d+ ", row)})
        print(code, "direct", sum(" | at " in r for r in rows),
              "indirect", sum(" | via " in r for r in rows))
        supplements[code] = index
    print(len(set.intersection(*entries)), "board entries in both indexes")
    total = 0
    for label, (code, indexed) in ASSIGNMENT.items():
        available = paths | {"INDEX.txt": supplements[code]} if indexed else paths
        total += check(reader, available, label, indexed)
    print(total, "retrieval lengths checked")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        main(Path(folder))
