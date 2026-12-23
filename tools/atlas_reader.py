"""Small logged text reader for the 1494 pilot. Use one private copy per reader.

Put a frozen archive at source/ beside this script. Optional INDEX.txt and
questions.txt are outside source/. Log only retrieval activity in reads.jsonl.
The interface measures access, not process isolation. Do not run untrusted input.
"""
import argparse
import json
import re
from pathlib import Path

BASE = Path(__file__).resolve().parent
LOG = BASE / "reads.jsonl"
TOTAL, MAX_OPS, PER_READ = 48_000, 32, 4_000


def files():
    root = BASE / "source"
    paths = {p.relative_to(root).as_posix(): p for p in sorted(root.rglob("*"))
             if p.is_file() and not p.is_symlink()}
    if (BASE / "INDEX.txt").is_file():
        paths["INDEX.txt"] = BASE / "INDEX.txt"
    return paths


def matching(paths, pattern, scope, names_only):
    rx = re.compile(pattern, re.I)
    subset = re.compile(scope, re.I)
    for name, path in paths.items():
        if names_only:
            if rx.search(name):
                yield name
            continue
        if not subset.search(name):
            continue
        data = path.read_bytes()
        if b"\0" in data[:4096]:
            continue
        for n, line in enumerate(data.decode(errors="replace").splitlines(), 1):
            hit = rx.search(line)
            if hit:
                start = max(0, hit.start() - 95) if len(line) > 260 else 0
                cut = line[start:start + 260]
                yield f"{name}:{n} " + ("…" if start else "") + cut + (
                    "…" if len(line) > start + 260 else "")


def lines(paths, args):
    if args.op == "read":
        if args.value not in paths:
            yield "Unknown path"
            return
        data = paths[args.value].read_bytes()
        if b"\0" in data[:4096]:
            yield "Binary file"
            return
        for i, line in enumerate(data.decode(errors="replace").splitlines(), 1):
            if i >= args.start:
                yield f"{i} {line}"
            if i >= args.end:
                break
    else:
        yield from matching(paths, args.value, args.scope, args.op == "files")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("op", choices=["questions", "files", "search", "read"])
    cli.add_argument("value", nargs="?", default="")
    cli.add_argument("start", type=int, nargs="?", default=1)
    cli.add_argument("end", type=int, nargs="?", default=10**9)
    cli.add_argument("-p", "--scope", default=".")
    cli.add_argument("-n", type=int, default=PER_READ, help="text character cap")
    args = cli.parse_args()
    if args.op == "questions":
        print((BASE / "questions.txt").read_text())
        return
    prior = [json.loads(line) for line in LOG.read_text().splitlines()] if LOG.exists() else []
    left = TOTAL - sum(x["chars"] for x in prior)
    if left <= 0 or len(prior) >= MAX_OPS:
        print("End of retrieval budget.")
        return
    budget = min(PER_READ, max(args.n, 1), left)
    text = ""
    try:
        for line in lines(files(), args):
            text += line + "\n"
            if len(text) >= budget:
                break
    except re.error as err:
        text = f"Regex error: {err}"
    result = (text or "(no hits)")[:budget]
    row = {**vars(args), "chars": len(result)}
    with LOG.open("a") as fh:
        print(json.dumps(row, ensure_ascii=False), file=fh)
    print(result.rstrip())
    print(f"[remaining: {MAX_OPS-len(prior)-1} operations, {left-len(result)} characters]")


if __name__ == "__main__":
    main()
