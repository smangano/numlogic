"""Replay finite 1494 results. Default mode checks witnesses without calling SAT.

Use --solver cadical or --solver z3 to re-establish all solver lower bounds.
Use --write only to regenerate the reports, never to replace a failed check.
"""

import argparse
import csv
from io import StringIO
import json

import conflicts
import controls
from machine import Cut, normalize
from partitions import DATA, solve, adjacent
from widening import summary

# Budgets independently rejected by both solvers. Smaller budgets can leave
# colors unused. A rejection at the larger ceiling also applies at the tight one.
UNSAT = dict(
    tight={11: 10, 12: 8, 13: 6, 14: 6}, uniform={7: 6, **{n: 4 for n in range(8, 15)}}
)


def decode(text):
    msg = tuple(int(ch, 36) for ch in text)
    assert normalize(msg) == msg
    return msg


def write_or_compare(name, text, write):
    path = DATA / name
    if write:
        path.write_text(text)
    elif path.read_text() != text:
        raise ValueError(f"report mismatch in {name}")


def solve_lowers(cuts, records, solver, seconds):
    for kind, cases in UNSAT.items():
        for n, k in cases.items():
            rec = records[n, kind]
            stat, _ = solve(
                cuts[n],
                rec["ceiling"],
                k,
                rec["clique_lows"],
                seconds,
                solver,
                strengthen=(kind == "tight" and n == 11),
            )
            print(solver, n, kind, k, stat, flush=True)
            assert stat["status"] == "unsat"


def literal_replay(n, c, labels, checks):
    """Check the saved partition and every failure with the base-six decoder."""
    tick = controls.make_tick(controls.TABLES["1494"])
    for name, record in checks.items():
        msg = labels[name]
        if record["safe"]:
            if name != "saved":
                continue
            result = controls.check(tick, n, c, msg)
            assert (result["vertices"], result["highs"], result["checks"]) == (
                record["vertices"],
                record["highs"],
                record["covered"],
            )
            continue
        path = record["inputs"]
        assert path[0] < 1 << n
        assert tick(path[-1]) == record["overflow"] >= 1 << c
        for x, y in zip(path, path[1:]):
            z = tick(x)
            assert z >> n == y >> n and msg[z % (1 << n)] == msg[y % (1 << n)]


def bounds(cuts, kind, msgs, records, colors):
    rows = []
    graphs = {}
    for n, a in cuts.items():
        rec = records[n, kind]
        c = rec["ceiling"]
        assert c == (a.peak if kind == "tight" else 2 * n + 1)
        assert a.highs == rec["high_halves"] and len(a.rows) == rec["reached_rows"]
        labels = a.messages()
        labels["coloring"] = colors[n, kind]
        labels["saved"] = msgs[n]
        checks = {key: a.close(word, c) for key, word in labels.items()}
        literal_replay(n, c, labels, checks)
        # Independent flat indexing check. The same observation on one row
        # must give the same proof, whether indexed by a product or a number.
        assert normalize(9 * p + 3 * q + r for p, q, r, _ in a.low) == labels["joint"]
        for name in ("spatial", "scanner"):
            assert not checks[name]["safe"] or checks["joint"]["safe"]
        assert rec["profiles"] == checks["profile"]["messages"]
        assert rec["accepted_pairs"] == checks["profile"]["vertices"]
        assert checks["profile"]["covered"] == len(a.rows)
        best = checks["saved"]
        assert best["safe"]
        lo = max(
            1 + int(not checks["empty"]["safe"]),
            rec["clique_size"],
            UNSAT[kind].get(n, 0) + 1,
            UNSAT["uniform"].get(n, 0) + 1,
        )
        hi = best["messages"]
        assert lo <= hi
        rows.append(
            dict(
                n=n,
                kind=kind,
                ceiling=c,
                reached=len(a.rows),
                reached_highs=len(a.highs),
                incidences=rec["incidences"],
                distinct_edges=rec["edges"],
                clique=rec["clique_size"],
                messages_lo=lo,
                messages_hi=hi,
                bits_lo=(lo - 1).bit_length(),
                bits_hi=(hi - 1).bit_length(),
                vertices=best["vertices"],
                included_highs=best["highs"],
                included_rows=best["covered"],
            )
        )
        graphs[n] = checks
    return rows, graphs


def test_pair(cuts, kind, code, widths, solver, seconds):
    a, b = cuts[5], cuts[6]
    c, d = (a.peak, b.peak) if kind == "tight" else (11, 13)
    msg = decode(code)
    k = max(msg) + 1
    r = a.close(msg, c)
    child = msg + tuple(k + i for i in msg)
    s = b.close(child, d)
    assert r["safe"] and s["safe"]
    literal_replay(5, c, {"saved": msg}, {"saved": r})
    literal_replay(6, d, {"saved": child}, {"saved": s})
    group = widths[5]["next"]["lows"]
    if kind == "tight":
        assert len(group) == k == 5
    else:
        assert len(group) == 3 and k == 4
        if solver:
            status, _ = adjacent(a, b, c, d, k - 1, group, seconds, solver)
            print(solver, "5 to 6 uniform", k - 1, status)
            assert status == "unsat"
    return dict(parent=r, child=s)


def format_report(value, indent=0):
    """Keep witness arrays on one line and indent nested objects."""
    if not isinstance(value, dict) or not value:
        return json.dumps(value)
    rows = [
        " " * (indent + 2) + json.dumps(str(k)) + ": " + format_report(v, indent + 2)
        for k, v in value.items()
    ]
    return "{\n" + ",\n".join(rows) + "\n" + " " * indent + "}"


def main():
    if not __debug__:
        raise SystemExit("Checks require Python without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", choices=["cadical", "z3"])
    parser.add_argument("--seconds", type=int, default=180, help="per SAT instance")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    cuts = {n: Cut(n) for n in range(1, 15)}
    saved = json.loads((DATA / "messages.json").read_text())
    records = {}
    colors = {}
    for r in json.loads((DATA / "conflicts.json").read_text()):
        key = r["n"], r["kind"]
        records[key], colors[key] = conflicts.cell(*key, supplied=r)
    assert len(records) == 2 * len(cuts)
    if args.solver:
        solve_lowers(cuts, records, args.solver, args.seconds)
    table = []
    detail = {}
    for kind in ("tight", "uniform"):
        lookup = {**saved["tight"], **saved[kind]}
        msgs = {n: decode(lookup[str(n)]) for n in cuts}
        rows, checks = bounds(cuts, kind, msgs, records, colors)
        widths = summary(cuts, kind, msgs)
        pair = test_pair(cuts, kind, saved["extend5"][kind], widths, args.solver, args.seconds)
        detail[kind] = dict(closure=checks, extension=widths, pair5=pair)
        for row in rows:
            w = widths[row["n"]]
            row.update(
                next_lower=len(w["next"]["lows"]) if "next" in w else "",
                next_saved=w.get("next_saved_states", ""),
                through14_lower=len(w["through_end"]["lows"]),
                through14_profiles=w["profile_states"],
                through14_saved=w["saved_states"],
            )
        table.extend(rows)
    buf = StringIO()
    wr = csv.DictWriter(buf, list(table[0]), lineterminator="\n")
    wr.writeheader()
    wr.writerows(table)
    write_or_compare("bounds.csv", buf.getvalue(), args.write)
    report = format_report(detail)
    assert json.loads(report) == json.loads(json.dumps(detail))
    write_or_compare("checks.json", report + "\n", args.write)
    print("Replayed all 28 cells and linked witnesses.")
    if not args.solver:
        print("Uses recorded SAT lower bounds. Supply --solver to recheck them.")


if __name__ == "__main__":
    main()
