"""Check the high-count complement. Pass the compiled switch_common_dense binary."""
from itertools import combinations
from math import comb
from subprocess import run
import sys

from audit_alternative import require
from audit_single import Graph


def direct(k, bound):
    """Reconstruct the low bits by solving the affine equation for the entire word."""
    g = Graph(k)
    passing = 0
    fixed = []
    period = 2*(g.length-1)
    slots = [i for i in range(period) if i not in (1, 2) and i%2 != k%2]
    for blanks in range(len(slots)+3-bound):
        for zeros in combinations(slots, blanks):
            ones = {1, 2} | (set(slots)-set(zeros))
            a, b = 1, 0
            for i in range(k):
                if i%period in ones:
                    a, b = 3*a, 3*b+(1<<i)
            x = (-b*pow(a, -1, g.Q)) % g.Q
            if g.guard(x) or not g.survives(x):
                continue
            passing += 1
            if g.move(x, 1) == x:
                fixed.append(f"{k} {x} {len(ones)} " + ("both" if g.move(x, 0) == x else "B"))
    return passing, sorted(fixed)


def verify(binary, last, bound, expected, totals):
    result = run([binary, "5", str(last), str(bound)], check=True, capture_output=True, text=True)
    log = [list(map(int, row.split())) for row in result.stderr.splitlines()]
    require([row[0] for row in log] == list(range(5, last+1)), log)
    hits = sorted(result.stdout.splitlines())
    require(hits == sorted(expected), hits)
    for k, tested, passing, fixed, common in log:
        free = (k-1)//2-1
        require(tested == sum(comb(free, i) for i in range(bound-2, free+1)), (k, tested))
        subset = [line for line in hits if line.startswith(f"{k} ")]
        require(fixed == len(subset) and not common, (k, fixed, common))
        if 0 < tested <= 10000:
            require(direct(k, bound) == (passing, subset), k)
    counts = sum(row[1] for row in log), sum(row[2] for row in log)
    require(counts == totals, counts)
    print(f"Widths 5 to {last}, S_B >= {bound}, {counts[0]} starts, "
          f"{counts[1]} pass, {len(hits)} B fixed, 0 common.")


if __name__ == "__main__":
    verify(sys.argv[1], 33, 2, ["18 85262 7 B", "24 2013486 6 B", "32 268624782 11 B"],
           (98300, 9785))
    verify(sys.argv[1], 90, 37, [], (447696482, 42915945))
