"""Validate the post-run witnesses from Claude's review at 547a3fea.

Keep these completely separate from proposal order and hit counts. We check
the positive solutions, not the floating-point solver or its negative answers.
"""
from itertools import chain, islice
import json

from . import d222search, d222tasks, priced, rank_search, scanner


def scanner_terms(reader):
    """Each fitted digit charge is one plus copies of a state event."""
    terms = []
    for i, n in enumerate(reader["pay"]):
        terms.extend([f"{d222search.DIGITS[i%2]}:state={i//2}"]*(n-1))
    for i, n in enumerate(reader["end"]):
        terms.extend([f"end:state={i}"]*n)
    return terms


def check(report):
    cases = {r["code"]: r for r in report["results"]}
    fitted = {c for c, r in cases.items() if r["direct"]}
    excluded = {c for c, r in cases.items() if {e["gap"] for e in r["exclusions"]} == {1, 2}}
    for c in fitted:
        args = cases[c]["direct"]
        compiled = d222search.compile_price(d222tasks.rows(c), scanner_terms(args), args["gap"])
        if compiled != args:
            raise ValueError("scanner price does not match the formula language")

    data = json.loads((d222tasks.HERE / "review.json").read_text())
    if [item["code"] for item in data] != [2469, 9450, 10134, 14235, 14252]:
        raise ValueError("unexpected post-run panel")
    fixed = set()
    for item in data:
        c = item["code"]
        table = scanner.table(d222tasks.rows(c))
        # One-based D2.13 order, matching Claude's results-small-memory.txt.
        ordered = chain.from_iterable(rank_search.shapes(n) for n in range(1, 5))
        i = item["readerIndex"]
        if type(i) is not int or i < 1 or next(islice(ordered, i-1, None), None) != tuple(item["memory"]["next"]):
            raise ValueError("review memory does not match its index")
        for key in ("fixed", "memory"):
            args = item[key]
            if key == "fixed":
                if args is None:
                    continue
                if d222search.compile_price(table, item["reviewTerms"], args["gap"]) != args:
                    raise ValueError("post-run formula differs from its reader")
                fixed.add(c)
            body = priced.produce(table, args, max_states=24)
            priced.check(table, args, body, max_states=24)
    if fixed & fitted or (fixed | fitted) & excluded or fixed | fitted | excluded != set(cases):
        raise ValueError("formula witnesses and stride exclusions do not partition the tasks")
    return data
