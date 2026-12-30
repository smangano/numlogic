"""D2.12 · Matched prefix conflicts on the D2.9 scanner sample."""
from pathlib import Path

from . import d2journal, d29, d29verify, d212bounds, d212verify
from .__main__ import read


PANEL = Path(__file__).resolve().parents[1] / "examples/d2/d29-routes.json"
FORMAT = "oel.d212.directions.v1"
DIRECTIONS = ("low", "high")
POLICIES = ("nonempty", "full")


def profiles(data, n, k, mode, direction, policy):
    """One representative [length, value] per distinct partial suffix map.

    Low-first suffixes use D2.9's positive high word. Index 0 denotes ε.
    High-first suffixes use a sentinel 1 followed by the exact suffix, so
    1, 10, 100 in binary denote ε, 0, 00 respectively. Blank cells never
    supply a conflict, even across different prefix lengths.
    """
    if (mode not in d29.MODES or direction not in DIRECTIONS or policy not in POLICIES
            or not 0 <= k <= n or (k == n and policy == "nonempty")):
        raise ValueError("invalid direction, task, ending policy or cut")
    if direction == "low" and policy == "nonempty":
        return d29.profiles(data, n, k, mode)
    rows = {}
    high = direction == "high"
    first = 1 << (k-1) if high and k else 0
    for p in range(first, 1 << k):
        masks = [0, 0, 0]
        if high:
            # p=0 is the empty prefix. The suffix must then start in 1.
            for m in range(int(policy == "nonempty" or not k), n-k+1):
                base = p << m
                mark = 1 << m
                for v in range(0 if k else mark//2, mark):
                    e, t = data[base + v]
                    if e in (1, 2):
                        masks[e-1 if mode == "route" else (-t) % 3] |= 1 << (mark + v)
        else:
            # A low prefix by itself is a complete word only if its top bit is 1.
            for h in range(0 if k and p.bit_length() == k else 1, 1 << (n-k)):
                e, t = data[p + (h << k)]
                if e in (1, 2):
                    masks[e-1 if mode == "route" else (-t) % 3] |= 1 << h
        rows.setdefault(tuple(masks), (k, p))
    return rows


def comparison(data, n, direction, policy):
    """Run the same clique and coloring algorithm at each cut and across cuts."""
    cuts = [dict(k=k) for k in range(n + int(policy == "full"))]
    result = dict(cuts=cuts)
    bounds = d29.bounds if direction == "low" else d212bounds.bounds
    for mode in d29.MODES:
        merged, start = {}, []
        for cut in cuts:
            k = cut["k"]
            rows = profiles(data, n, k, mode, direction, policy)
            proof, colors = bounds(rows)
            d212verify.check_coloring(data, n, mode, k, proof, colors, direction, policy)
            cut[mode] = len(proof["prefixes"])
            cut[mode+"Proof"] = proof
            for key, prefix in rows.items():
                merged.setdefault(key, prefix)
            if cut[mode] > len(start):
                index = {key: i for i, key in enumerate(merged)}
                keys = {p: masks for masks, p in rows.items()}
                start = [index[keys[tuple(p)]] for p in proof["prefixes"]]
        result[mode], colors = bounds(merged, start)
        d212verify.check_coloring(data, n, mode, None, result[mode], colors, direction, policy)
    return result


def build():
    original = read(PANEL)
    data = d29verify.verify(original)
    cases = []
    for ref in original["cases"]:
        n = ref["width"]
        case = dict(width=n, counts=ref["counts"])
        for policy in POLICIES:
            case[policy] = {d: comparison(data, n, d, policy) for d in DIRECTIONS}
        if case["nonempty"]["low"] != {k: ref[k] for k in ("route", "clock", "cuts")}:
            raise ValueError(f"low-first control at width {n} differs from D2.9")
        cases.append(case)
    report = dict(format=FORMAT, code=d29.CODE, rows=original["rows"], limit=d29.LIMIT, cases=cases)
    d212verify.verify(report, data)
    return report


def summary(report):
    """Separate raw search results from the best certified bounds across policies."""
    top = report["cases"][-1]
    bounds = {}
    for policy in POLICIES:
        bounds[policy] = {}
        for direction in DIRECTIONS:
            results = top[policy][direction]
            bounds[policy][direction] = {m: [len(results[m]["prefixes"]), results[m]["upper"]]
                                         for m in d29.MODES}
    # Every nonempty witness is still a witness when ε is allowed.
    strongest = {d: {m: max(bounds[p][d][m][0] for p in POLICIES) for m in d29.MODES}
                 for d in DIRECTIONS}
    return dict(seeds=sum(top["counts"]), widths=len(report["cases"]),
                graphs=sum(4*(2*n+3) for n in d29.WIDTHS), fullLowerBounds=strongest,
                cliqueIntervals=bounds)


def verify(submitted):
    expected = build()
    if d2journal.encode(submitted) != d2journal.encode(expected):
        raise ValueError("the saved direction comparison differs from the audited result")
    return summary(expected)
