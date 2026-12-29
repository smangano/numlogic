"""Group the mathematical comparisons left by the primary rules, without raw records.

Rows are normalized relations on the public, zero-based scanner alphabet.
Every table binding is assigned to its first additional explanation. The
structural steps are retrospective, outside the fixed sensitivity calculation.
"""
from collections import Counter, defaultdict
from pathlib import Path
import sys

import bounds
from complete import read, require
from diagnostic import HERE
import proof
from syntax import canonical

METHODS = ("extended", "width_bounds", "top_pair", "common_high_part", "strict_low_bits")
HEADER = ("scope", "guard", "op", "left", "right", *METHODS)


def group(details, tables):
    facts = [bounds.properties(t) for t in tables]
    by_form = defaultdict(lambda: defaultdict(set))
    for entry in details.values():
        if entry["category"] not in ("extended", "residual"):
            continue
        c = entry["claim"]
        s, a, b, *formula = c
        method = "extended" if entry["category"] == "extended" else bounds.explain(c, tables, facts)
        require(method in METHODS, "unexplained comparison")
        by_form[(s, *formula)][method].add((a,b))
    return by_form


def render(groups):
    lines = ["\t".join(HEADER)]
    for template, methods in sorted(groups.items()):
        cols = []
        for name in METHODS:
            cols.append(" ".join(str(a) if b < 0 else f"{a},{b}"
                                 for a,b in sorted(methods.get(name, ()))))
        lines.append("\t".join((*template, *(v or "-" for v in cols))))
    return "\n".join(lines)+"\n"


def records(text):
    header, *lines = text.splitlines()
    require(tuple(header.split("\t")) == HEADER, "header")
    seen = set()
    for line in lines:
        scope, guard, op, left, right, *columns = line.split("\t")
        for method, field in zip(METHODS, columns, strict=True):
            if field == "-":
                continue
            for binding in field.split():
                indices = list(map(int, binding.split(",")))
                if scope != "T":
                    indices.append(-1)
                a,b = indices
                c = scope, a, b, guard, op, left, right
                require(c not in seen and canonical(c) == c and proof.applicable(c), "bad binding")
                seen.add(c)
                yield method, c


def verify(text, tables):
    facts = [bounds.properties(t) for t in tables]
    counts = Counter()
    for method, c in records(text):
        if method != "extended":
            require(bounds.explain(c, tables, facts) == method, "missing structural explanation")
        counts[c[0],method] += 1
    return counts


if __name__ == "__main__":
    tables = read(HERE/"tables.json")
    if len(sys.argv) == 2:
        data = read(Path(sys.argv[1]))
        sys.stdout.write(render(group(data["details"], tables)))
    else:
        print(verify((HERE/"comparisons.tsv").read_text(), tables))
