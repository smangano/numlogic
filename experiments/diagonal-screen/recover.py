"""Optional discovery script. Print one CSV to stdout. See check.py for proof.

SciPy suggests a support and tight constraints. An independent integer check
is mandatory since a numerical solution alone is not a certificate.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import chain
from math import gcd, lcm
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

from check import HERE, counts, long_seeds, QUIET


def late_sample(code, parity):
    """Claude's complete slope-two sample, keeping each word's latest offset."""
    sys.path.insert(0, str(HERE.parents[1] / "claude/review/checks"))
    from diagonal_onset import sample as onset_sample

    for (phase, u), (v, offset, (seed, level)) in onset_sample(code, 2).items():
        if phase == parity and offset >= 301:
            yield seed, level, u, v


def sample(code):
    """First 1,600 distinct nonempty input words of the K=6 replay."""
    table = [code // 6**i % 6 for i in range(6)]
    quiet = bytes([QUIET[code]])
    seen = set()
    for x in chain(range(1, 2**14), long_seeds()):
        n = x.bit_length()
        span, stride = (60, 2) if n <= 14 else (600, 14)
        first = n + n%2 + 1
        word = bytes([x & 1])
        pending = {}
        for s in range(1, n + span + 1):
            bit = (x >> s) & 1
            out = bytearray()
            for cell in word:
                row = table[cell]
                out.append((row & 6) + bit)
                bit = row & 1
            if s % 2 == 0:
                out.append(bit)
            word = bytes(out)
            if s in pending:
                yield x, s-2, pending.pop(s), word.lstrip(quiet)
                if len(seen) == 1600:
                    return
            if s in range(first, n + span - 1, stride):
                u = word.lstrip(quiet)
                if u and u not in seen:
                    seen.add(u)
                    pending[s+2] = u


def integer_ray(equations, n):
    """Solve sparse homogeneous equations with the last variable fixed at 1."""
    stack = []
    while equations:
        degree = Counter(j for row in equations for j in row if j != n)
        pivot = min(equations, key=len)
        equations.remove(pivot)
        j = min((i for i in pivot if i != n), key=degree.get)
        stack.append((j, pivot))
        for row in equations:
            if j not in row:
                continue
            a, b = row[j], pivot[j]
            for i in row:
                row[i] *= b
            for i, value in pivot.items():
                row[i] = row.get(i, 0) - value*a
            factor = gcd(*row.values()) or 1
            for i in list(row):
                if row[i]:
                    row[i] //= factor
                else:
                    del row[i]
        equations = list(filter(bool, equations))
    if len(stack) != n:
        raise ValueError("Numerical support did not determine a unique ray")
    values = {n: Fraction(1)}
    for j, row in reversed(stack):
        values[j] = -sum(values[i]*v for i, v in row.items() if i != j) / row[j]
    d = lcm(*(x.denominator for x in values.values()))
    return [int(d * values[j]) for j in range(n)]


def recover(code, parity=None):
    pairs = list(sample(code) if parity is None else late_sample(code, parity))
    windows = {}
    gain = []
    for i, (_, _, u, v) in enumerate(pairs):
        gain.append(len(v)-len(u))
        diff = counts(v, 6)
        diff.subtract(counts(u, 6))
        for key, a in diff.items():
            if a:
                windows.setdefault(key, {})[i] = a
    data, rows, cols = [], [], []
    for j, terms in enumerate(windows.values()):
        for i, a in terms.items():
            data.append(a)
            rows.append(j)
            cols.append(i)
    matrix = coo_matrix((data, (rows, cols)), shape=(len(windows), len(pairs))).tocsr()
    boundary = np.array([b"^" in w or b"$" in w for w in windows])
    inside, ends = matrix[~boundary], matrix[boundary]
    lp = linprog(np.ones(len(pairs)), A_ub=-inside, b_ub=np.zeros(inside.shape[0]),
                 A_eq=vstack([ends, coo_matrix([gain])]), b_eq=[0]*ends.shape[0]+[1],
                 method="highs")
    if not lp.success:
        raise ValueError(lp.message)
    indices = [i for i, x in enumerate(lp.x) if x > 1e-8]
    column = {i: j for j, i in enumerate(indices)}
    n = len(indices)
    equations = [{j: gain[i] for i, j in column.items() if gain[i]} | {n: -1}]
    for edge, terms in zip(boundary, windows.values()):
        if edge or abs(sum(lp.x[i]*a for i, a in terms.items())) < 1e-6:
            row = {column[i]: a for i, a in terms.items() if i in column}
            if row:
                equations.append(row)
    multipliers = integer_ray(equations, n)
    ray = dict(zip(indices, multipliers))
    if min(multipliers) <= 0 or sum(gain[i]*v for i, v in ray.items()) <= 0:
        raise ValueError("Invalid ray")
    for edge, terms in zip(boundary, windows.values()):
        change = sum(a*ray.get(i, 0) for i, a in terms.items())
        if change < 0 or (edge and change):
            raise ValueError("Invalid window balance")
    print("seed,level,multiplicity")
    for i, v in ray.items():
        print(*pairs[i][:2], v, sep=",")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("code", type=int, choices=QUIET)
    parser.add_argument("--at-301", choices=("even", "odd"),
                        help="use the specified parity from seed width + 301 onward")
    args = parser.parse_args()
    recover(args.code, {None: None, "even": 0, "odd": 1}[args.at_301])
