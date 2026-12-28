"""Collect all LP scores once, checking integer witnesses before sending them to Lean."""
import argparse
from fractions import Fraction
import json
from math import lcm
import os
from pathlib import Path
import sys
from time import monotonic, process_time
import warnings

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
import scipy
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix

from readers import CODES, pool, rows_of, signature


def raw(rows, q, x):
    # Both machines flush within two zero inputs.
    value = 0
    for i in range(x.bit_length() + 2):
        q, z = rows[2*q + ((x >> i) & 1)]
        value += z << i
    return value


def inequalities(rows, dfa, graph):
    """Every row is sum(positive columns) <= sum(negative columns).
    Columns: bit charges, end charges, signed credits, boundary slack.
    """
    starts, nodes, edges = graph
    end = len(dfa)
    credit = end + end//2
    slack = credit + len(nodes)

    def price(state, x):
        cols = []
        while x:
            col = 2*state + x%2
            cols.append(col)
            state = dfa[col]
            x //= 2
        return cols + [end+state]

    for r in range(end//2):
        yield [end+r], [2*r, end+dfa[2*r]]  # upper zero padding
    for u, (q, a, r) in enumerate(nodes):
        yield price(r, raw(rows, q, 1)), price(a, 1) + [credit+u]
        for b in (0, 1):
            z = rows[2*q+b][1]
            yield [2*r+z, credit+edges[2*u+b]], [2*a+b, credit+u]
    for b in (0, 1):
        yield [credit+starts[b]], [b, slack]
        yield price(0, raw(rows, 0, b)//2), price(0, b) + [slack]


def exact(solution, constraints, n):
    """Certify a scaled rational solution using unbounded Python integers."""
    fr = [Fraction(float(x)).limit_denominator(5040) for x in solution]
    scale = lcm(*(f.denominator for f in fr))
    v = [int(f*scale) for f in fr]
    if v[-1] != 0 or min(v[:2*n]) < scale or min(v[2*n:3*n]) < 0:
        return None
    for left, right in constraints:
        if sum(v[j] for j in left) > sum(v[j] for j in right):
            return None
    return v[:3*n]


def score(code, dfa, graph):
    n = len(dfa)//2
    constraints = list(inequalities(rows_of(code), dfa, graph))
    width = 3*n + len(graph[1]) + 1
    rr, cc, data = [], [], []
    for i, (left, right) in enumerate(constraints):
        for side, sign in ((left, 1), (right, -1)):
            rr.extend([i]*len(side))
            cc.extend(side)
            data.extend([sign]*len(side))
    mat = coo_matrix((data, (rr, cc)), shape=(len(constraints), width)).tocsr()
    bounds = [(1, None)]*(2*n) + [(0, None)]*n + [(None, None)]*len(graph[1]) + [(0, None)]
    target = np.zeros(width)
    target[-1] = 1

    def solve():
        # SciPy forwards these options to HiGHS.
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", "Unrecognized options.*threads.*", OptimizeWarning)
            return linprog(target, A_ub=mat, b_ub=np.zeros(len(constraints)),
                           bounds=bounds, method="highs-ds",
                           options={"threads": 1, "time_limit": 15.0})

    optimum = solve()
    if not optimum.success:
        return {"status": "lp-error", "detail": optimum.message}, None
    slack = round(max(0.0, float(optimum.fun)), 8)
    if slack:
        return {"slack": slack, "status": "positive"}, None
    bounds[-1] = (0, 0)
    target[-1] = 0
    target[:3*n] = 1
    charges = solve()
    if not charges.success:
        return {"status": "second-lp-error", "detail": charges.message, "slack": slack}, None
    sol = exact(charges.x, constraints, n)
    if sol is None:
        return {"status": "rounding-error", "slack": slack}, None
    # The generator reconstructs the least padding-compatible end charges.
    # A canonical nonempty word always finishes in a state entered by 1.
    for s in dfa[::2]:
        sol[2*n+s] = 0
    return {"status": "integer", "slack": slack}, dict(code=code, g=1, n=n, dfa=dfa, sol=sol)


def run(code, folder):
    started, cpu = monotonic(), process_time()
    counts, space = pool(code)
    setup = process_time() - cpu
    rows = []
    for i, (spec, dfa, graph) in enumerate(space):
        mark = process_time()
        result, cert = score(code, dfa, graph)
        used = process_time() - mark
        result.update(id=i, spec=spec, dfa=signature(dfa), states=len(dfa)//2,
                      joint=len(graph[1]), cpu=round(used, 7))
        if cert:
            result["file"] = f"c{code}-{i:03}.json"
            (folder / result["file"]).write_text(json.dumps(cert, separators=(",", ":"))+"\n")
        rows.append(result)
        if cert or i % 50 == 0 or result["status"] != "positive":
            print(code, i, spec, result["status"], round(monotonic()-started, 2), flush=True)
    report = dict(code=code, counts=counts, setup_cpu=round(setup, 6),
                  cpu=round(process_time()-cpu, 6), seconds=round(monotonic()-started, 6),
                  python=sys.version.split()[0], scipy=scipy.__version__, numpy=np.__version__,
                  rows=rows)
    (folder/f"pool-{code}.json").write_text(json.dumps(report, separators=(",", ":"))+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    folder = parser.parse_args().folder
    folder.mkdir(parents=True, exist_ok=False)
    for code in CODES:
        run(code, folder)
