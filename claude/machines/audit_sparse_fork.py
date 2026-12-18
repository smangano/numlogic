"""Build the inverse and fork results or check the bounded-count enumeration.

See paper/switch-sparse-fork.md. The second invocation uses a compiled
C++ binary, Python integers and the Graph implementation in audit_single.
"""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
from subprocess import run

from audit_alternative import build, require, ROOT, LEAN
from audit_compensation import MODULES as DEPS
from audit_single import Graph
from switch_single import T

CHECKS = {
    "TwoLoops": "recurrent fork",
    "Decode": "last",
    "Lookahead": "observation advance shift cost window",
    "Inverse": """high even_inverse even_unique even_filter odd_inverse odd_unique
        odd_filter final_pair odd_arrival odd_endpoint even_arrival even_endpoint
        arrival odd_return odd_fork even_trap odd_second odd_previous odd_return9
        high_return sibling_parity sibling_unique sibling_ranges recurrent_odd merge_A merge_AB""",
    "Silent": "split bounds unit lift no_repeat limit",
    "SilentCharge": "charge bound ten",
    "ForkCost": "lower charge alternatives heavy_pair heavy_path",
    "Merge": "forbid noFour example16 project lift projectHistory liftHistory noFourOdd",
    "SparseFork": "necessary indefinite table no_loop excluded",
}
MODULES = [m for m in DEPS if m not in ("AffineCycle", "OrdinaryBound", "AffineExample", "Injection")]
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


def observe(g, x):
    count = 0
    for _ in range(2*(g.length-1)):
        count += x%2
        x = T(x)
    return count, x


def verify(g, x, bound):
    if not 0 < x < g.Q or g.guard(x) or not g.encounter(x) or not g.survives(x):
        return None
    a, b = g.move(x, 0), g.move(x, 1)
    if not g.survives(a) or not g.survives(b):
        return None
    stats = tuple(observe(g, v)[0] for v in (x, a, b))
    value = max(stats) if bound <= 10 else 2*stats[0]+stats[1]+stats[2]
    return (g.k, x, *stats) if value <= bound else None


def replay(binary, minimum, bound):
    r = run([binary, str(minimum), str(bound)], check=True, capture_output=True, text=True)
    rows = r.stdout.splitlines()
    values = set()
    for line in rows:
        k, s, a, b, h, code = line.split()
        k, s, a, b, h = map(int, (k, s, a, b, h))
        g = Graph(k)
        require(k >= minimum and len(code) == g.length-1 and set(code) <= set("01"), line)
        x = h
        # Undo the ordinary shortcut ticks, in reverse order, without modular arithmetic.
        for i in reversed(range(len(code))):
            p, q = (int(code[i]), i == 0) if k%2 else (i == 1, int(code[i]))
            for bit in (q, p):
                x, rem = divmod(2*x-bit, 3**bit)
                require(rem == 0 and x%2 == bit, line)
        require(observe(g, x) == (s,h), line)
        if (v := verify(g, x, bound)) is not None:
            values.add(v)
    print(len(rows), "candidate rows,", len(values), "distinct starts with two passing children")
    return values


def direct(last, bound):
    # Choose the full parity word (including bits beyond the shorter
    # window) without using either of the moving-lookahead recurrences.
    for k in range(5, last+1):
        g = Graph(k)
        free = [i for i in range(k) if i%2 != k%2 and i not in (1, 2)]
        inv = pow(3, -1, g.Q)
        maximum = bound if bound <= 10 else (bound-4)//2
        for size in range(min(maximum, len(free))+1):
            for extra in combinations(free, size):
                if sum(i < 2*(g.length-1) for i in extra)+2 > maximum:
                    continue
                ones = {1, 2, *extra}
                x = 0
                for i in reversed(range(k)):
                    x = ((2*x-1)*inv if i in ones else 2*x) % g.Q
                if (v := verify(g, x, bound)) is not None:
                    yield v


def lifetime(g, x, cap=10):
    if not g.survives(x):
        return 0
    require(cap > 0, (g.k, x))
    return 1 + max(lifetime(g, g.move(x, a), cap-1) for a in (0, 1))


def check(binary):
    small = {r for r in replay(binary, 5, 8) if r[0] <= 36}
    expected = set(direct(36, 8))
    require(small == expected and len(small) == 11, (small-expected, expected-small))
    print("Direct parity search agrees on all 11 positive controls at widths 5 to 36.")
    control = {r for r in replay(binary, 5, 24) if r[0] <= 30}
    comparison = set(direct(30, 24))
    require(len(control) == 3 and control == comparison, (control-comparison, comparison-control))
    print("Combined-cost control agrees at widths 5 to 30 on", len(control), "starts.")
    table = replay(binary, 58, 10)
    text = (LEAN / "SmallMachineSparseFork.lean").read_text().split("def starts :")[1].split("def check")[0]
    cert = [(int(k), int(x)) for k, x in re.findall(r"\((\d+),(\d+)\)", text)]
    require(sorted((k,x) for k,x,*_ in table) == cert and len(cert) == 23, table)
    hist = Counter((k, lifetime(Graph(k), x)) for k,x in cert)
    require(max(d for k,d in hist) == 4, hist)
    print("Counts by (width, first depth at which every word fails)", sorted(hist.items()))

    costs = replay(binary, 58, 38)
    hist = Counter(lifetime(Graph(k), x) for k, x, *_ in costs)
    require(hist == {2: 67, 3: 29, 4: 5, 6: 1, 7: 1}, hist)
    print("Counts by first depth at which every word fails", sorted(hist.items()))
    g, x = Graph(65), 2152930666306756294
    require((65,x,8,12,10) in costs, x)
    paths = {"": x}
    for expected in ("A B", "AA BB", "AAB", "AABA", "AABAA", "AABAAA", ""):
        paths = {word+letter: z for word, y in paths.items()
                 for b, letter in enumerate("AB") if g.survives(z := g.move(y, b))}
        require(sorted(paths) == expected.split(), paths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path)
    args = parser.parse_args()
    if args.binary:
        if not __debug__:
            raise RuntimeError("Use Python with assertions enabled")
        check(args.binary.resolve())
    else:
        build(MODULES+list(CHECKS), THEOREMS, tuple(CHECKS))
