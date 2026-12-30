"""Re-read D2.9 witnesses on their original inputs. No new orbit census."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from . import d2journal, d28, d29verify, scanner
from .__main__ import read

PANEL = Path(__file__).resolve().parents[1] / "examples/d2/d29-routes.json"
MODES = ("route", "clock")
ROWS = scanner.table(d28.decode(14031))


def endings(data, width, a, b, mode):
    """All distinguishing positive completions in increasing order."""
    if mode not in MODES:
        raise ValueError("expected route or clock")
    k, p = a
    j, q = b
    for h in range(1, 1 << (width - max(k, j))):
        e, t = data[p + (h << k)]
        f, u = data[q + (h << j)]
        if e in (1, 2) and f in (1, 2) and (e != f if mode == "route" else t % 3 != u % 3):
            yield h


def menu(data, width, prefixes, mode, previous):
    used, forced = Counter(), Counter()
    for a, b in combinations(prefixes, 2):
        choices = endings(data, width, a, b, mode)
        h = next(choices, None)
        if h is None:
            raise ValueError("D2.9 pair has no witness")
        used[h] += 1
        if next(choices, None) is None:
            forced[h] += 1
    return dict(pairs=sum(used.values()), first=[[h, used[h], forced[h]] for h in sorted(used)],
                reused=len(used.keys() & previous), cores=len({h // (h & -h) for h in used}))


def zeros(data, width):
    """Columns k, j, jointly labelled, opposite exits, first opposing h or zero."""
    out = []
    for k, j in combinations(range(width), 2):
        both = opposite = first = 0
        for h in range(1, 1 << (width-j)):
            a, b = data[h << k][0], data[h << j][0]
            if a in (1, 2) and b in (1, 2):
                both += 1
                if a != b:
                    opposite += 1
                    first = first or h
        out.append([k, j, both, opposite, first])
    return out


def build():
    saved = read(PANEL)
    data = d29verify.verify(saved)
    previous = {mode: set() for mode in MODES}
    cases = []
    for row in saved["cases"]:
        w = row["width"]
        case = dict(width=w)
        for mode in MODES:
            case[mode] = menu(data, w, row[mode]["prefixes"], mode, previous[mode])
            previous[mode] = {h for h, _, _ in case[mode]["first"]}
        case["zeros"] = zeros(data, w)
        cases.append(case)
    return dict(format="oel.d210.continuations.v1", code=14031, cases=cases)


def encode(report):
    cases = ",\n".join(json.dumps(c, separators=(",", ":")) for c in report["cases"])
    return ('{"format":' + json.dumps(report["format"]) +
            ',"code":' + str(report["code"]) + ',"cases":[\n' + cases + "\n]}\n")


def verify(submitted):
    report = build()
    if d2journal.encode(submitted) != d2journal.encode(report):
        raise ValueError("the submitted continuation audit differs from the D2.9 witnesses")
    top = report["cases"][-1]
    return dict(widths=len(report["cases"]), zeroPairs=len(top["zeros"]),
                **{m: len(top[m]["first"]) for m in MODES})


def inverse(y):
    """Undo one unshifted A scan. A zero after the top bit resets the state."""
    if type(y) is not int or y < 0:
        raise ValueError("expected a natural number")
    x = q = 0
    for i in range(y.bit_length() + 1):
        b = (y >> i) & 1
        x |= (b ^ int(q != 0)) << i
        q = (q + 1) % 3 if b else 0
    return x


def lift(h, k):
    """Transfer a gap witness from the empty prefix to k low zeros."""
    if type(h) is not int or h <= 0 or type(k) is not int or k < 0:
        raise ValueError("expected a positive ending and a nonnegative position")
    for _ in range(k + k % 2):
        h = inverse(h)
    return h << (k % 2)


def example(position, gap, mode="route"):
    """Demonstrate a known witness. No search beyond the 16-bit source panel."""
    if not 0 <= position <= 512 or not 1 <= gap < 16:
        raise ValueError("display accepts positions 0–512 and gaps 1–15")
    data = d29verify.observations()
    h = next(endings(data, 16, (0, 0), (gap, 0), mode), None)
    result = dict(mode=mode, position=position, gap=gap, sourceEnding=h)
    if h is None:
        return dict(result, status="no_witness_in_panel")
    high = lift(h, position)
    delay = position + position % 2
    paths = []
    for extra in (0, gap):
        base = h << extra
        exit_value, ticks = data[base]
        seed = high << (position + extra)
        path = scanner.orbit(ROWS, seed, ticks + delay)
        if (path[delay] != base or path[-2:] != [exit_value, 0] or 0 in path[:-1]):
            raise RuntimeError("lift did not preserve the first entrance")
        paths.append(dict(start=seed, atDelay=base, ticks=ticks + delay, route=exit_value,
                          phase=(-ticks-delay) % 3, path=path))
    return dict(result, status="verified", ending=high, delay=delay, paths=paths)
