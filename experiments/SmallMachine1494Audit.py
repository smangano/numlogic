"""Independent scalar checks for the frozen 1494 results. No new samples."""
import json
from pathlib import Path
import re
from collections import Counter

from SmallMachine1494Holdout import seeds
from SmallMachine1494Search import (SEED, cycle_tables, moves, primitives, rings, rows,
                                    tick, training)

ROOT = Path(__file__).resolve().parents[1]


def score(formula, x, table):
    vals = primitives(x, table, 14)
    h = max(16, formula['bias'] + sum(
        c * vals[a] for c, a, u, v in formula['terms'] if not u or vals[u] > vals[v]))
    return h, max(y.bit_length() for y in rows(x, h+1))


def check():
    fit = json.loads((ROOT/'results/1494-search/fit.json').read_text())
    test = json.loads((ROOT/'results/1494-search/test.json').read_text())
    cycles, oracle, domain = training()
    assert len(domain) == fit['training_rows'] == 29340
    assert set(oracle.data) == set(domain) | {0}
    # Check the full table of labels locally. Future peaks on cycles are
    # recomputed by traversing one lap, preventing arbitrary inflated labels.
    for ring in cycles:
        peak = max(x.bit_length() for x in ring)
        assert all(oracle.data[x][0] == peak for x in ring)
    for x in domain:
        peak, steps = oracle.data[x]
        future, wait = oracle.data[tick(x)]
        assert peak == max(x.bit_length(), future)
        assert steps == (0 if peak == x.bit_length() else wait+1)
    assert oracle.data[SEED] == (80, 144) and oracle.data[228142836191] == (40, 212)

    table = cycle_tables(cycles, 14)[2]
    lean = (ROOT/'lean/SmallMachine1494ClockFailure.lean').read_text()
    entries = re.findall(r'\((\d+), (\d+)\)', lean.split('def fees :')[1].split('def code')[0])
    assert sorted(table.items()) == [(int(x), int(y)) for x, y in entries]
    blind = list(rings(seeds()))
    late = Counter()
    for ring in blind:
        peak = max(x.bit_length() for x in ring)
        for x in ring:
            if max(y.bit_length() for y in rows(x, 17)) < peak:
                late[len(ring)] += 1
    assert late == {21: 36}
    assert sum(moves(x, 14) not in table for r in blind for x in r) == test['unseen_patterns']
    for key, tag in fit['selected'].items():
        formula = fit['formulas'][tag]
        x, h, previous, when, peak = test['wide']['models'][tag]['witness']
        assert score(formula, x, table) == (h, previous)
        after = score(formula, tick(x), table)
        assert previous < after[1] == peak and h < when
        print(key, tag, x, 'first tick (horizon, score)', (h, previous), '->', after)
    print('Checked training peak labels, the Lean fee table and the holdout floor (36 of 861).')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions to run the audit.')
    check()
