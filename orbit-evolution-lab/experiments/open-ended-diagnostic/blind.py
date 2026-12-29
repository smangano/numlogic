"""Post-run only. Run python3 -B blind.py PRIVATE_RUN_DIR OUTPUT_MD.

Only the Markdown leaves the custodian. Keep blind-key.json with the logs
until judgments are signed. Selection consumes the review seed in proposal
order, then draws from the two failure reservoirs. The shuffle is independent.
"""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
from random import Random
import sys

import diagnostic as d
from oel import scanner


GROUP = {"discard": "1", "near": "2-near", "four": "2-four",
         "available": "3", "unsupported": "4", "partial": "5",
         "partial_failure": "5", "no_challenge": "5", "unknown": "5"}


def verified(run, here):
    receipt = json.loads((run / "receipt.json").read_bytes())
    if receipt["valid"] is not True:
        raise ValueError("invalid run")

    def check(path, expected):
        if d.digest(path) != expected:
            raise ValueError("checksum mismatch for " + path.name)

    check(run / "summary.json", receipt["summary"])
    summary = json.loads((run / "summary.json").read_bytes())
    check(here / "manifest.json", summary["manifest"])
    manifest = json.loads((here / "manifest.json").read_bytes())
    if any(manifest["seeds"][k] != d.SEEDS[k] for k in ("review", "shuffle")):
        raise ValueError("review seeds changed since freeze")
    check(here / "tables.json", manifest["files"]["tables.json"])
    tables = [scanner.table(rows) for rows in json.loads((here / "tables.json").read_bytes())]
    for phase, record in zip(("fit", "challenge", "check"), summary["phases"], strict=True):
        if record["phase"] != phase:
            raise ValueError("unexpected phase")
        check(run / (phase + ".jsonl.gz"), record["sha256"])
    return receipt["summary"], summary["overall"], tables


def candidates(run, overall):
    """Join only coverage and screen flags. Never condition on a proof verdict."""
    coverage = {}
    for i, event, *payload in d.lines(run / "check.jsonl.gz"):
        if event == "scope":
            if i in coverage or payload[0] not in ("available", "unsupported"):
                raise ValueError("invalid coverage record")
            coverage[i] = payload[0]

    challenge = {}
    for i, event, screen in d.lines(run / "challenge.jsonl.gz"):
        if event != "challenge" or i in challenge:
            raise ValueError("invalid challenge record")
        status = d.disposition(screen)
        challenge[i] = coverage.pop(i, "unknown") if status == "passed" else status
    if coverage:
        raise ValueError("unmatched coverage")

    raw = distinct = 0
    fitting = d.lines(run / "fit.jsonl.gz")
    for i, cost, claim in fitting:
        raw += 1
        j, event, data = next(fitting)
        if i != raw or i != j or type(cost) is not int:
            raise ValueError("unpaired proposal")
        if event == "alias":
            continue
        if event == "discard":
            status = "discard"
        elif event == "fit":
            status = d.disposition(data)
            if status == "passed":
                status = challenge.pop(i, "no_challenge")
        else:
            raise ValueError("invalid fitting record")
        distinct += 1
        yield i, claim, status
    if challenge or raw != overall.get("raw", 0) or distinct != overall.get("distinct", 0):
        raise ValueError("unreconciled proposal counts")


def sample(items):
    rng = Random(d.SEEDS["review"])
    pools = {group: [] for group in GROUP.values()}
    sizes = Counter()
    for i, claim, status in items:
        group = GROUP[status]
        pool = pools[group]
        sizes[group] += 1
        # Algorithm R. Each failure subgroup may need all ten places.
        slot = len(pool) if len(pool) < 10 else rng.randrange(sizes[group])
        if slot < 10:
            entry = dict(id=i, claim=claim, group=group, status=status)
            if slot == len(pool):
                pool.append(entry)
            else:
                pool[slot] = entry

    short = {g: max(0, 5 - sizes[g]) for g in ("2-near", "2-four")}
    for group, other in (("2-near", "2-four"), ("2-four", "2-near")):
        pool = pools[group]
        # Taking a prefix would bias selection when the reservoir never filled.
        pools[group] = rng.sample(pool, min(len(pool), 5 + short[other]))
    groups = {g: dict(size=sizes[g], drawn=len(pool)) for g, pool in pools.items()}
    groups["2"] = {k: groups["2-near"][k] + groups["2-four"][k] for k in ("size", "drawn")}
    entries = [item for pool in pools.values() for item in pool]
    Random(d.SEEDS["shuffle"]).shuffle(entries)
    return dict(groups=groups, shortfall_before_backfill=short, entries=entries)


LEGEND = """# Scanner questions

Which statements deserve investigation, and why? Please record your own
judgment before consulting other sources. You can mark an item unsure.

**Reply once per item** · Number | Investigate? yes / no / unsure | Why? | Familiar before today?

Reviewer ____________________   Date ____________________

## How to read a statement

Each map starts a tick in state 0. Read the input's binary digits from
least significant to most significant, followed by two extra zeros. Zero
has no digits before those two zeros. Drop the first emitted bit. Read the
remaining bits least significant first to get the next number.

- A superscript counts ticks. Restart in state 0 each time. Two inputs run independently.
- `width` counts binary digits and `ones` counts set bits. Both give 0 at zero.
- `low` takes the last two binary digits and `high` takes the first two, in ordinary written order. Use the number itself if it has fewer than two digits.
- For example, 13 is 1101 in binary, so its width is 4, ones is 3, low is 1 and high is 3.

Each column gives the current state and input bit. Each cell gives the next state and emitted bit.

| Map | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 |
|---|---|---|---|---|---|---|"""


def statement(claim, names):
    scope, a, b, guard, op, left, right = claim
    bindings = {"A": names[a]}
    if scope == "T":
        bindings["B"] = names[b]

    def term(t):
        if t in ("0", "1", "2"):
            return t
        kind, label, ticks, var = t.removeprefix("+")
        z = var if ticks == "0" else f"{bindings[label]}{'⁰¹²³⁴⁵⁶'[int(ticks)]}({var})"
        if kind == "v":
            return z
        obs = {"w": "width", "p": "ones", "l": "low", "h": "high"}[kind]
        return f"{obs}({z})" + (" + 1" if t.startswith("+") else "")

    quantifier = "For all integers x, y ≥ 0" if scope == "P" else "For every integer x ≥ 0"
    if guard == "wide":
        quantifier = ("For all integers x ≥ 4 and y ≥ 0" if scope == "P"
                      else "For every integer x ≥ 4")
    condition = {"-": "", "even": " with x even", "odd": " with x odd",
                 "wide": "", "tail": " with ⌊x/2⌋ = ⌊y/2⌋",
                 "width": " with width(x) = width(y)"}[guard]
    relation = {"=": "=", "<": "<", "<=": "≤"}[op]
    maps = ", ".join(bindings.values())
    return f"{maps} · {quantifier}{condition}, `{term(left)} {relation} {term(right)}`."


def render(entries, tables):
    # Use first appearance in the shuffled packet, preserving unused bindings.
    names = {}
    for entry in entries:
        scope, a, b, *_ = entry["claim"]
        for index in ((a, b) if scope == "T" else (a,)):
            if index not in names:
                names[index] = "M" + str(len(names) + 1).translate(
                    str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉"))
    lines = [LEGEND]
    for index, name in names.items():
        cells = " | ".join(f"{q}, {bit}" for q, bit in tables[index])
        lines.append(f"| {name} | {cells} |")
    lines.extend(("", "## Statements", ""))
    for number, entry in enumerate(entries, 1):
        lines.extend((f"**{number:02}** · " + statement(entry["claim"], names), ""))
    return "\n".join(lines)


def publish(run, output, *, here=d.HERE):
    key = run / "blind-key.json"
    if os.path.lexists(output) or os.path.lexists(key) or output.resolve() == key.resolve():
        raise FileExistsError("packet and private key need separate, unused paths")
    summary, overall, tables = verified(run, here)
    data = sample(candidates(run, overall))
    packet = render(data["entries"], tables).encode("utf-8")
    data.update(summary=summary, packet=hashlib.sha256(packet).hexdigest(),
                seeds={k: d.SEEDS[k] for k in ("review", "shuffle")})
    with output.open("xb") as out:
        with open(key, "x", opener=lambda path, flags: os.open(path, flags, 0o600)) as private:
            json.dump(data, private, indent=2, sort_keys=True)
            private.write("\n")
        out.write(packet)


if __name__ == "__main__":
    publish(*map(Path, sys.argv[1:]))
