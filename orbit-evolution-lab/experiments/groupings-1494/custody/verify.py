"""Offline custody only. Run with python3 -I -B verify.py and CaDiCaL on PATH.

Reads the pinned objects locally, rechecks the fixture and prints only its
commitment. Compare stdout with SHA256 on every subsequent run. No arguments,
candidate inputs, search imports, partial output or on-disk fixture.

Canonical format v1: ASCII JSON with compact separators and one final LF.
Each array entry in source order is [move_string, minimum_starting_bits].
The inclusive floor applies once at the beginning. Do not sort or deduplicate.
"""

import ast
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys


REV = "374c49e644314cd7ca38fc5459ad5814b36bd6a3"
BASE = "claude/review/checks/structure-1494/"
HERE = Path(__file__).resolve().parent


def require(ok):
    if not ok:
        raise ValueError


def pinned(path, oid):
    # Check the path in the pinned tree and the actual bytes before using them.
    data = subprocess.run(
        ["git", "--no-replace-objects", "cat-file", "blob", REV + ":" + path],
        cwd=HERE, env=dict(os.environ, GIT_NO_LAZY_FETCH="1"),
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        check=True,
    ).stdout
    header = b"blob %d\0" % len(data)
    require(hashlib.sha1(header + data).hexdigest() == oid)
    return data.decode("utf-8")


def definitions(nodes, **bindings):
    # Execute only reviewed definitions from byte-pinned sources. Never
    # import a working-tree module or invoke the old search/checker main.
    code = compile(ast.Module(body=nodes, type_ignores=[]), "<pinned>", "exec")
    exec(code, bindings)
    return bindings


def only(items):
    item, = items
    return item


def recheck(builder):
    header = f"p cnf {builder.n} {len(builder.clauses)}\n"
    rows = (" ".join(map(str, clause)) + " 0\n" for clause in builder.clauses)
    result = subprocess.run(
        ["cadical", "-q"], input=(header + "".join(rows)).encode("ascii"),
        cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    )
    require(result.returncode == 20 and b"s UNSATISFIABLE" in result.stdout.splitlines())


def verify():
    require(len(sys.argv) == 1 and sys.flags.optimize == 0)
    note = pinned("notes/1494-speed.md", "0ab457e765eed6f08d86867b691b269d3351e621")
    log = pinned(BASE + "cegar-1494.log", "0be5a259d1ca5dbb1110a1bf561278fcc647b15f")
    check = ast.parse(pinned(BASE + "cegar_check.py", "215abc14cfb47eb82556d046c7be964eb53fc6e9"))
    sat = ast.parse(pinned(BASE + "satclimb.py", "5900c33be106a4f9365cd30af1057d7d86cf8973"))

    # Compare an independent, strict two-field parser with the prior checker
    # line for line. The checker has no per-record overrides in this revision.
    main = only(n for n in check.body if getattr(n, "name", None) == "main")
    parse = main.body[:2]
    tag = only(n.value for n in ast.walk(parse[1])
               if isinstance(n, ast.Constant) and isinstance(n.value, str))
    fields = [line.split() for line in log.splitlines()]
    words = [word for row in fields if row[:1] == [tag] for _, word in [row]]
    original = definitions(parse, open=lambda _: io.StringIO(log), path=None)
    require(words == original["words"] and len(words) == 91)

    # The note states the per-record implication separately from the uniform
    # bound in section 6. The latter is a cross-check, never a replacement
    # for the individual floors.
    require("at least $k + T$ bits" in note)
    section = re.split(r"^##\s*6\.", note, flags=re.M)[1]
    section = re.split(r"^##\s*7\.", section, flags=re.M)[0]
    require(r"$W = \max_F (k_F + L_F)$" in section)
    stated = only(re.findall(
        r"\*\*(\d+) \w+ words, the longest \w+ (\d+) \w+, \$W = (\d+)\$", section))
    require(tuple(map(int, stated[:2])) == (len(words), max(map(len, words))))

    checker = definitions([n for n in check.body if isinstance(n, ast.Assign)
                           or getattr(n, "name", None) == "kept"])
    encode = definitions([n for n in sat.body
                          if getattr(n, "name", None) in ("Builder", "build_word")])
    moves = only(n for n in sat.body if getattr(n, "name", None) == "moves_of")
    branch = only(n for n in ast.walk(moves)
                  if isinstance(n, ast.IfExp) and isinstance(n.orelse, ast.IfExp))
    up, down = branch.body.value, branch.orelse.body.value
    require(up != down and checker["KEEP"] >= 1)

    records = []
    for word in words:
        # Independently recompute the kept-width requirement using every
        # prefix (including the empty prefix), then check the free-cut CNF.
        heights = [0]
        for move in word:
            heights.append(heights[-1] + {up: 2, down: -1}[move])
        kept = checker["KEEP"] - min(heights)
        require(kept == checker["kept"](word))
        builder, _ = encode["build_word"](word, kept, free=True)
        recheck(builder)
        records.append([word, kept + len(word)])
    require(max(floor for _, floor in records) == int(stated[2]))
    payload = json.dumps(records, ensure_ascii=True, separators=(",", ":")) + "\n"
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


if __name__ == "__main__":
    try:
        commitment = verify()
    except Exception:
        sys.exit("Custody verification blocked.")
    print(commitment)
