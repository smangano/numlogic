"""The familiar D2.13 controls. The single-task prover never imports this panel."""
from . import d2journal, d27, d28, d213

# Public controls from the protocol, including a scanner that just halves.
PANEL = (23649, 315, 11502, 25902, 28350, 7998)


def task(code):
    return dict(rows=d28.decode(code), goal="cycles")


def price_comparison(left, right):
    """Post-run credit audit. Positive rescaling and translation preserve order.

    Compare across all canonical words with the D2.7 product. At 256 both
    prices exceed their empty-word fees (nine digits, fees at most eight).
    This fixes the only possible scale. Shift by opposite fees to keep
    the two transformed readers nonnegative.
    """
    def normalize(r, scale, extra):
        return dict(r, pay=[scale*x for x in r["pay"]],
                    end=[scale*x + extra for x in r["end"]])

    a = d27.price(left, 256) - left["end"][0]
    b = d27.price(right, 256) - right["end"][0]
    lhs = normalize(left, b, a*right["end"][0])
    rhs = normalize(right, a, b*left["end"][0])
    return dict(equal=d27.compare(left, right), affine=d27.compare(lhs, rhs))


def build():
    # Finish discovery before trying a single definition on a different table.
    cases = [dict(code=code, **d213.solve(task(code))) for code in PANEL]
    frozen = [(case["code"], term) for case in cases if (term := d213.extract(case))]
    for case in cases:
        for src, term in frozen:
            if case["code"] == src:
                continue
            replay = d213.reuse(task(case["code"]), term)
            if replay["runs"][0] != case["runs"][1]:
                raise RuntimeError("recipient base solver changed")
            case["runs"].append(dict(replay["runs"][1], source=src))
    for case in cases:
        reference = case["runs"][0]["winner"]
        for run in case["runs"][1:]:
            if reference and run["winner"]:
                run["comparison"] = price_comparison(reference["reader"], run["winner"]["reader"])
    return dict(format=d213.FORMAT, budget=d213.BUDGET, cases=cases)


def attribution(cases):
    """Count missing controls, alternatives and duplicate handoffs explicitly."""
    stats = dict(generated=[], base=[], direct=[], syntax=[], ordered=[], marked=[],
                 restored=[], replacements=[], same_price=[], ahead_of_controls=[],
                 controls_only=[])
    sent = dict(total=0, base_first=0, no_proof=0, added_over_base=0)
    added = set()
    for case in cases:
        code = case["code"]
        runs = {r["method"]: r for r in case["runs"] if r["source"] is None}
        for method in ("generate", "base", "direct", "syntax", "ordered"):
            if runs[method]["winner"]:
                stats["generated" if method == "generate" else method].append(code)
        if case["counter"]["winner"]:
            stats["marked"].append(code)
        baseline = any(code in stats[key] for key in ("base", "direct", "syntax", "ordered", "marked"))
        generated = code in stats["generated"]
        if generated != baseline:
            stats["ahead_of_controls" if generated else "controls_only"].append(code)
        if "restore" in runs:
            if not runs["remove"]["winner"] and runs["restore"]["winner"]:
                stats["restored"].append(code)
            other = runs["without"]
            if other["winner"]:
                stats["replacements"].append(code)
                if other["comparison"]["equal"]["equal"]:
                    stats["same_price"].append(code)
        for run in case["runs"]:
            if run["method"] != "transfer":
                continue
            sent["total"] += 1
            if runs["base"]["winner"]:
                sent["base_first"] += 1
            elif not run["winner"]:
                sent["no_proof"] += 1
            else:
                sent["added_over_base"] += 1
                added.add((code, run["ingredient"]))
    sent["distinct_additions"] = sorted(added)
    stats["transfer"] = sent
    return stats


def verify(report, *, replay=False, export=None):
    expected = build()
    if d2journal.encode(report) != d2journal.encode(expected):
        raise ValueError("D2.13 regression differs from the complete reconstruction")
    return dict(format=d213.FORMAT, cases=len(expected["cases"]), results=attribution(expected["cases"]),
                lean=d213.replay(expected["cases"], export) if replay or export else None)
