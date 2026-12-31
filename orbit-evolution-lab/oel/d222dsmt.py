"""Replay D2.22d infeasible samples with fresh SMT-LIB, without the finder."""
from functools import lru_cache
import subprocess

from . import scanner


def _coefficients(dest, x):
    """One charge per actual digit, then one fee, including on empty input."""
    counts = [0] * (len(dest) * 3 // 2)
    state = 0
    for bit in reversed(format(x, 'b') if x else ''):
        edge = 2 * state + int(bit)
        counts[edge] += 1
        state = dest[edge]
    counts[len(dest) + state] = 1
    return counts


def _sum(terms):
    if not terms:
        return '0'
    return terms[0] if len(terms) == 1 else '(+ ' + ' '.join(terms) + ')'


def _le(last, earlier):
    # Cancel common costs before sending a comparison to the solver.
    left, right = [], []
    for i, (u, v) in enumerate(zip(last, earlier)):
        if u != v:
            term = f'w{i}' if abs(u-v) == 1 else f'(* {abs(u-v)} w{i})'
            (left if u > v else right).append(term)
    return f'(<= {_sum(left)} {_sum(right)})'


def _problem(reader, trajectory, m, direct):
    dest, samples = reader['next'], reader['samples']
    if (not isinstance(dest, (tuple, list)) or len(dest) not in (2, 4, 6)
            or any(type(q) is not int or not 0 <= q < len(dest)//2 for q in dest)):
        raise ValueError("invalid D2.22d price reader")
    if not isinstance(samples, (tuple, list)) or not samples:
        raise ValueError("expected nonempty D2.22d samples")
    lines = ['(set-logic QF_LRA)', '(set-option :timeout 30000)']
    for i in range(len(dest) * 3 // 2):
        lines.append(f'(declare-const w{i} Real)')
        lines.append(f'(assert (>= w{i} {1 if i < len(dest) else 0}))')
    for x, t in samples:
        if (type(x) is not int or x < 0 or x.bit_length() > 256
                or type(t) is not int or not m <= t <= 128 or (direct and t != m)):
            raise ValueError("invalid D2.22d sample")
        *block, last = (_coefficients(dest, u) for u in trajectory(x, t))
        choices = ' '.join(_le(last, earlier) for earlier in block)
        lines.append(f'(assert (or {choices}))')
    lines.append('(check-sat)')
    return '\n'.join(lines)


def verify(rows, readers, *, m=8, direct=False):
    """Return the number of UNSAT readers. Every other answer fails replay.

    Each check is independent. Reset declarations and assertions between readers
    so that one contradiction cannot cause another reader to pass.
    """
    if type(m) is not int or not 1 <= m <= 8 or type(direct) is not bool:
        raise ValueError("invalid control")
    table = scanner.table(rows)

    @lru_cache(maxsize=4096)
    def trajectory(x, t):
        initial = []
        for i in range(t):
            if i < (1 if direct else m):
                initial.append(x)
            x = scanner.tick(table, x)
        return (*initial, x)

    for start in range(0, len(readers), 32):
        block = readers[start:start+32]
        query = '\n(reset)\n'.join(_problem(r, trajectory, m, direct) for r in block)
        try:
            run = subprocess.run(['z3', '-in', '-smt2'], input=query + '\n',
                                 capture_output=True, text=True, timeout=30 * len(block) + 5)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise RuntimeError(f"D2.22d solver unavailable or timed out: {e}") from e
        answers = run.stdout.split()
        if run.returncode or run.stderr.strip() or len(answers) != len(block):
            raise RuntimeError(f"D2.22d solver output failure at reader {start}: "
                               f"{run.stderr[:200]} {run.stdout[:200]}")
        for j, answer in enumerate(answers):
            if answer == 'sat':
                raise ValueError(f"D2.22d reader {start+j} admits a fit to the supplied samples")
            if answer != 'unsat':
                raise RuntimeError(f"D2.22d reader {start+j} undecided: {answer}")
    return len(readers)
