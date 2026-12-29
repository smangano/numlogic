"""Consequence counts for D1, restricted to the fragment in CLOSE.md.

Run python3 -B deductions.py PATH_TO_LOCAL_REPORT.json. No access to rows,
scanner outputs or proof search. Roots are verified *instances* of predicted
templates, including instances for which no outside contrast was observed.
Derived facts keep a first-derivation DAG. A template may be explained on
some, all or none of its contrasting bindings.
"""
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys

from complete import LOCAL, read, require
from custodian import predictions, statement
import diagnostic as d
from syntax import canonical, GUARDS


def primary(c):
    """All one-premise D1 rules. Context includes actual table indices."""
    s, a, b, g, op, l, r = c
    if g == "-":
        for guard in GUARDS[s]:
            if guard != "-":
                yield "restrict", (s, a, b, guard, op, l, r)
        if s != "T" and max(l[2], r[2]) < "2":
            def tick(t):
                return t[:2] + str(int(t[2])+1) + t[3]
            yield "shift", (s, a, b, g, op, tick(l), tick(r))
    if op in ("=", "<"):
        yield "weaken", (s, a, b, g, "<=", l, r)
    if op == "=":
        yield "reverse", (s, a, b, g, "<=", r, l)
    if s == "S":
        # For the y version of an unconditional premise, use P exchange.
        yield "introduce_y", ("P", a, -1, g, op, l, r)
    if s == "P":
        if g in ("tail", "width", "-"):
            def exchange(t):
                return t[:3] + ("y" if t[3] == "x" else "x")
            yield "exchange", (s, a, b, g, op, exchange(l), exchange(r))
        # y = x makes the relational guards true. Other guards still apply.
        sg = "-" if g in ("tail", "width") else g
        yield "diagonal", ("S", a, -1, sg, op, l[:3]+"x", r[:3]+"x")
        if g == "width":
            for t, alt in (("wA0x", "wA0y"), ("wA0y", "wA0x")):
                if l == t:
                    yield "equal_width", (s, a, b, g, op, alt, r)
                if r == t:
                    yield "equal_width", (s, a, b, g, op, l, alt)


def extra(c, n):
    """Additional single-premise rules for the sensitivity analysis."""
    s, a, b, g, op, l, r = c
    if s == "S":
        for j in range(n):
            if j == a:
                continue
            def role(t):
                return t if a < j or t[2] == "0" else t[0] + "B" + t[2:]
            yield "introduce_table", ("T", min(a,j), max(a,j), g, op, role(l), role(r))
    if l[0] != "v":
        return
    yield "width_order", (s, a, b, g, "=" if op == "=" else "<=", "w"+l[1:], "w"+r[1:])
    if op != "=" or max(l[2], r[2]) == "2":
        return
    for label in ("AB" if s == "T" else "A"):
        if all(t[2] == "0" or t[1] == label for t in (l, r)):
            # No mixed words such as A(B(x)) in the grammar.
            def apply_map(t):
                return "v" + label + str(int(t[2])+1) + t[3]
            yield "congruence", (s, a, b, g, op, apply_map(l), apply_map(r))


def identities(n):
    for i in range(n):
        for v in "xy":
            for k in "012":
                for obs in "vw":
                    t = f"{obs}A{k}{v}"
                    yield "P", i, -1, "-", "=", t, t
        yield "P", i, -1, "width", "=", "wA0x", "wA0y"


def close(roots, n, extended=False):
    """Least fixed point. Only mark first derivations, with earlier parent indices."""
    known, steps = {}, []
    def add(c, rule, *premises):
        c = canonical(c)
        if c not in known:
            known[c] = len(steps)
            steps.append((c, rule, premises))

    for c in sorted(roots):
        add(c, "verified_prediction")
    if extended:
        for c in identities(n):
            add(c, "identity")
    left, right = defaultdict(list), defaultdict(list)
    for index, (c, _, _) in enumerate(steps):
        for rule, child in primary(c):
            add(child, rule, index)
        if not extended:
            continue
        for rule, child in extra(c, n):
            add(child, rule, index)
        op, x, y = c[4:]
        if op == "=":
            continue
        ctx = c[:4]
        # Only chain edges within one binding, guard and common middle term.
        for z, rel, parent in left[ctx,y]:
            if z == x and rel == op == "<=":
                add((*ctx, "=", x, y), "antisymmetry", index, parent)
            add((*ctx, "<" if "<" in (op,rel) else "<=", x, z),
                "transitivity", index, parent)
        for z, rel, parent in right[ctx,x]:
            if z == y and rel == op == "<=":
                add((*ctx, "=", x, y), "antisymmetry", parent, index)
            add((*ctx, "<" if "<" in (op,rel) else "<=", z, y),
                "transitivity", parent, index)
        left[ctx,x].append((y, op, index))
        right[ctx,y].append((x, op, index))
    require(not any(c[4] == "<" and c[5] == c[6] for c in known), "inconsistent closure")
    return known, steps


def amounts(targets, layers):
    all_forms = {statement(c) for c in targets}
    rows = {}
    for label, layer in layers.items():
        matches = targets.intersection(layer)
        some = {statement(c) for c in matches}
        missing = {statement(c) for c in targets - matches}
        rows[label] = dict(bindings=len(matches), any_template=len(some),
                           all_bindings_template=len(all_forms - missing),
                           partial_template=len(some & missing))
    return rows


def report(data, forecasts, n, stop_id):
    verified = {canonical(c): i for i, _, c, ok, _ in data if ok}
    require(len(verified) == sum(ok for i, _, c, ok, _ in data), "duplicate proof")
    targets = {canonical(c) for i, _, c, ok, contrast in data if ok and contrast}
    roots = {name: {c for c in verified if statement(c) in templates}
             for name, templates in forecasts.items()}
    exact = roots["codex"] | roots["claude"]
    simple, first = close(exact, n)
    broad, second = close(exact, n, extended=True)
    require(exact <= simple.keys() <= broad.keys(), "lost derivations")
    layers = dict(contrasts=targets, **roots, overlap=roots["codex"] & roots["claude"],
                  exact=exact, primary=set(simple), extended=set(broad))
    groups = dict(all=targets, **{s:{c for c in targets if c[0]==s} for s in "SPT"})
    counts = {s: amounts(rows, layers) for s, rows in groups.items()}
    pending = defaultdict(list)
    details = {}
    for c in sorted(targets):
        status = ("exact" if c in exact else "primary" if c in simple else
                  "extended" if c in broad else "residual")
        if c not in simple:
            pending[statement(c)].append([c[1], c[2], status])
        details[str(verified[c])] = dict(claim=c, category=status,
                                        primary=simple.get(c), extended=broad.get(c))
    require(str(stop_id) in details, "stop was not contrasted")
    return dict(counts=counts, stopped=details[str(stop_id)],
                unique_predictions={name:len(s) for name,s in forecasts.items()},
                union_templates=len(set.union(*forecasts.values())),
                verified_roots=len(exact), roots_with_ids=[(c, verified[c]) for c in sorted(exact)],
                after_primary=pending, details=details, primary_steps=first, extended_steps=second)


def analyze():
    seals = read(d.HERE/"seals.json")
    forecasts = {name:predictions(LOCAL/(name+".json"), seals[name]) for name in ("codex","claude")}
    done = read(LOCAL/"completion.json")
    require(d.digest(LOCAL/"outcomes.json")==done["outcomes_sha256"], "outcome digest")
    return report(read(LOCAL/"outcomes.json"), forecasts, len(read(d.HERE/"tables.json")),
                  read(LOCAL/"receipt.json")["stop"][1])


if __name__ == "__main__":
    result = analyze()
    d.dump(Path(sys.argv[1]), result)
    print(json.dumps({k: result[k] for k in ("counts", "stopped", "verified_roots",
                                           "unique_predictions","union_templates")}, indent=2))
