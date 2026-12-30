"""D2.8 panel and post-search comparison. Reference clocks never enter synthesis."""
import json

from . import d2journal, d28clock as clock, d28lean, d28verify
from .rank_search import shapes

FORMAT = "oel.d28.clocks.v1"
CONTROLS = (315, 1494)
REMAINING = (14031, 1611, 11286, 20358, 23643, 28724)
PROJECTIONS = (18015, 28707)
PANEL = CONTROLS + REMAINING + PROJECTIONS


def decode(code):
    if type(code) is not int or not 0 <= code < 6**6:
        raise ValueError("expected a three-state scanner code")
    return [list(divmod(code//6**i % 6, 2)) for i in range(6)]


def compare(reader, reference, g):
    """BFS on paired readers. Only stop after a one, handling zero separately."""
    a, b = reader["next"], reference["next"]
    def diff(s, t):
        return (reader["labels"][s]-reference["labels"][t]) % g
    delta = diff(a[1], b[1])
    queue = [(0, 0)]
    via = {(0, 0): (0, 1)}
    for s, t in queue:
        x, place = via[s, t]
        for bit in (0, 1):
            pair = a[2*s+bit], b[2*t+bit]
            if bit and diff(*pair) != delta:
                return dict(witness=x+place)
            if pair not in via:
                via[pair] = x+place*bit, 2*place
                queue.append(pair)
    return dict(rotation=delta, zero=reader["labels"][0])


def benchmark(case):
    """Compare the selected solution only after all transitions and labels are frozen."""
    if case["code"] == 315:
        # Seek the first one in an even or odd position, then remember that answer.
        ref = dict(next=[1, 2, 0, 3, 2, 2, 3, 3], labels=[0, 1, 0, 1])
        g = 2
    elif case["code"] == 1494:
        ref = dict(next=[1, 1, 2, 2, 0, 0], labels=[0, 1, 2])
        g = 3
    else:
        return
    for trial in case["trials"]:
        if trial["g"] == g and trial["reader"]:
            trial["match"] = compare(trial["reader"], ref, g)


def build(codes=PANEL, progress=None):
    report = dict(format=FORMAT, shapes=[sum(1 for _ in shapes(n)) for n in clock.SIZES], cases=[])
    for code in codes:
        data = decode(code)
        case = dict(code=code, rows=data, trials=clock.search(data))
        benchmark(case)
        report["cases"].append(case)
        if progress:
            progress(case)
    return report


def encode(report):
    """Stable layout, one scanner per line."""
    head = '{"format":' + json.dumps(report["format"]) + ',"shapes":' + json.dumps(report["shapes"])
    cases = "\n,".join(json.dumps(c, separators=(",", ":")) for c in report["cases"])
    return head + ',"cases":[\n' + cases + "\n]}\n"


def verify(submitted, *, replay=False, export=False):
    """Recompute the full panel, independently test the evidence and optionally
    compile the regenerated proofs. No text from a submitted file reaches Lean.
    """
    expected = build()
    if d2journal.encode(submitted) != d2journal.encode(expected):
        raise ValueError("the saved clocks do not reproduce the fixed D2.8 comparison")
    result = d28verify.check_evidence(expected)
    result["replayed"] = replay or export
    if replay or export:
        source = d28lean.replay(expected)
        if export:
            return source
    return result
