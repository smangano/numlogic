"""Public D2.22a replay. Keep helper provenance and direct controls outside enumeration."""
from . import d213fit, d217window, d222search, d222tasks, scanner

HERE = d222tasks.HERE


def controls(rows):
    shape = tuple(q for q, _ in rows)
    direct = None
    for gap in (1, 2):
        direct = d213fit.fit(rows, shape, gap)
        if direct is not None:
            break
    for gap in range(1, 5):
        result = d217window.search(rows, dict(kind="window", gap=gap))
        if result["args"] is not None:
            return dict(direct=direct, window=gap, windowArgs=result["args"])
    return dict(direct=direct, window=0, windowArgs=None)


def match_length(x):
    """Claude's 40338 control. Match W backwards, in the low-first direction."""
    pair = x % 4
    bits = x >> 2
    length = 0
    while True:
        word = {1: 0b101, 2: 0b011}[pair]
        for i in range(3):
            if bits % 2 != (word >> i) % 2:
                return length
            bits >>= 1
            length += 1
        pair = 3-pair


def direct_block():
    table = scanner.table(d222tasks.rows(40338))
    failures = []
    for gap in (1, 2):
        for x in range(256):
            if x % 4 not in (1, 2):
                continue
            y = scanner.orbit(table, x, gap)[-1]
            if match_length(y) > match_length(x):
                failures.append(dict(gap=gap, x=x, y=y, before=match_length(x), after=match_length(y)))
                break
        else:
            raise ValueError("no short witness for the direct W control")
    return failures


def generate():
    tasks = d222tasks.check()["tasks"]
    # The bounded, ordered search sees only the six rows. Run it to completion
    # before even trying the separately scored controls.
    results = [dict(code=t["code"], **d222search.find(t["rows"])) for t in tasks]
    for t, result in zip(tasks, results):
        result.update(controls(t["rows"]))
    return dict(budgets=list(d222search.BUDGETS), alphabet=list(d222search.ALPHABET),
                results=results, matcher=direct_block())


def check():
    data = generate()
    if (HERE / "report.json").read_text() != d222tasks.render(data):
        raise ValueError("D2.22 search differs from the saved baseline")
    return data


def summary(report):
    results = report["results"]
    for budget in report["budgets"]:
        hits = [r for r in results if 0 < r["rank"] <= budget]
        yield f"{budget:,} proposals   {len(hits)}/{len(results)} tables, " \
              f"{len({d222tasks.family(r['code']) for r in hits})} families with a hit"
    for label, test in (
            ("Fitted scanner", lambda r: r["direct"]),
            ("Window", lambda r: r["window"]),
            ("Any method", lambda r: r["rank"] or r["direct"] or r["window"]),
            ("Both strides excluded on misses", lambda r: len(r["exclusions"]) == 2),
            ("Unresolved outside controls and exclusions", lambda r: not (
                r["rank"] or r["direct"] or r["window"] or len(r["exclusions"]) == 2))):
        codes = [str(r["code"]) for r in results if test(r)]
        yield f"{label} ({len(codes)})  " + " ".join(codes)
