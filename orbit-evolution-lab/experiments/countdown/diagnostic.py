"""Eight-input diagnostic only. Uses the existing M12 grammar and evaluator."""
import itertools
import operator
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from oel.counts import enumerate_small
from oel.interpreter import measure
from oel.language import RULES
from oel.scanner import tick

# Raw (destination, emission) pairs only. Each scan starts at state 0.
ROWS = ((0, 0), (1, 0), (2, 0), (3, 0), (2, 0),
        (2, 1), (4, 0), (4, 1), (2, 1), (3, 1))
PANEL = range(8)
OPS = (operator.lt, operator.le, operator.eq, operator.ne, operator.ge, operator.gt)


def screen(rows):
    # The M12 table loader accepts only three states. Check these rows here.
    if len(rows) != 10 or any(q not in range(5) or e not in (0, 1) for q, e in rows):
        raise ValueError("expected ten five-state scanner rows")
    for q in range(5):
        for _ in range(2):
            q = rows[2*q][0]
        if rows[2*q][1]:
            raise ValueError("nonsilent scanner tail")
    images = [tick(rows, x) for x in PANEL]
    print("images", images)
    zeros = ["n", 0]
    hits = []
    groups = Counter()
    attempts = 0
    for cost in range(1, 5):
        for update in enumerate_small(RULES, "update", cost):
            fold = ["fold", ["pair", zeros, zeros], update, ["v"], ["u"]]
            # M12 requires a statement wrapper. Only the measurement runs.
            f = measure(["main", ["return", fold, zeros, ["n", 1]]], rows)
            vals = {x: f(x) for x in set(PANEL).union(images)}
            for op in OPS:
                attempts += 1
                if not all(op(vals[x], x.bit_length()) for x in PANEL):
                    continue
                if any(op(vals[x], 0) for x in PANEL if x):
                    continue
                signature = tuple(vals[x] for x in PANEL)
                failure = next(((x, i) for x, i in itertools.product(PANEL, range(1, 4))
                                if op(vals[x], i) and not op(vals[images[x]], i-1)), None)
                groups[op.__name__, signature, failure] += 1
                if failure is None:
                    hits.append((cost, update, op.__name__, signature))
    print("after start and expiry", sum(groups.values()))
    for (op, values, failure), n in groups.items():
        print(n, op, values, "first failed step (input, clock)", failure)
    print("attempts", attempts, "survivors", len(hits))
    for hit in hits:
        print(hit)


if __name__ == "__main__":
    screen(ROWS)
    # Change one emission. Now 1 is fixed and misses the zero deadline.
    screen(ROWS[:2] + ((2, 1),) + ROWS[3:])
