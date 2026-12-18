"""Construct natural and arctic matrix certificates for a prescribed periodic label word."""

import argparse
from functools import reduce
from math import gcd
from pathlib import Path
import subprocess
import sys

from CollatzMatrixCases import UPSTREAM_COMMIT


def centers(labels):
    period = len(labels)
    denominator = 9**period - 8**period
    numerator = sum(8**i * 9**(period-1-i) * digit for i, digit in enumerate(labels))
    phases = []
    for digit in labels:
        phases.append(numerator)
        numerator, remainder = divmod(9*numerator - denominator*digit, 8)
        assert remainder == 0
    assert numerator == phases[0]
    factor = reduce(gcd, phases, denominator)
    return denominator // factor, [n // factor for n in phases]


def registers(p, phases):
    """Only include indices a phase can read through exact digit cases."""
    pending = list(set(phases))
    indices = set(pending)
    while pending:
        j = pending.pop()
        for radix in (2, 3):
            for digit in range(radix):
                k, remainder = divmod(j + p*digit, radix)
                if remainder == 0 and k not in indices:
                    indices.add(k)
                    pending.append(k)
    return sorted(indices)


def valuation(n):
    return (n & -n).bit_length() - 1


def phase_markers(count):
    # The first seven names match the archived rule files.
    return ["dzyxwvu"[i] if i < 7 else f"phase{i}" for i in range(count)]


def interpretation(p, phases, indices):
    # A row is (source index, additive offset). A constant has source None.
    # A missing row gives zero in the natural semiring and -infinity in arctic.
    pos = {j: k for k, j in enumerate(indices)}
    budget = len(indices)
    letters = {}
    for radix, alphabet in ((2, "ab"), (3, "efg")):
        for digit, name in enumerate(alphabet):
            rows = []
            for j in indices:
                k, remainder = divmod(j+p*digit, radix)
                if remainder == 0:
                    row = (pos[k], int(radix == 2))
                else:
                    row = (None, 0) if radix == 2 else (budget, 0)
                rows.append(row)
            letters[name] = rows + [(budget, radix-1)]
    letters["c"] = [(None, valuation(p+j)) for j in indices] + [(None, (6*p).bit_length()-1)]
    for marker, j in zip(phase_markers(len(phases)), phases):
        letters[marker] = [(pos[j], 0)] + [None]*budget
    return letters


def rules(labels):
    marks = phase_markers(len(labels))
    result = []
    for i, digit in enumerate(labels):
        left, right = ("aaa", "ee") if digit == 0 else ("bbb", "gg")
        result.append((tuple(left) + (marks[i],), "->|", tuple(right) + (marks[(i+1) % len(labels)],)))
    for b in range(2):
        for t in range(3):
            q, r = divmod(3*b+t, 2)
            result.append((("ab"[b], "efg"[t]), "->=", ("efg"[q], "ab"[r])))
    for t, binary in enumerate(("cb", "caa", "cab")):
        result.append((("c", "efg"[t]), "->=", tuple(binary)))
    return result


def matrix(rows, arctic):
    """Sparse homogeneous matrix. Absent entries are the semiring zero."""
    d = len(rows)
    out = []
    for row in rows:
        entries = {}
        if row is not None:
            source, offset = row
            if arctic or offset:
                entries[d] = offset
            if source is not None:
                entries[source] = offset if arctic else 1
        out.append(entries)
    return out + [{d: 0 if arctic else 1}]


def compose(left, right, arctic):
    out = []
    for row in left:
        merged = {}
        for k, a in row.items():
            for j, b in right[k].items():
                if arctic:
                    value = a+b
                    merged[j] = max(merged.get(j, value), value)
                else:
                    merged[j] = merged.get(j, 0) + a*b
        out.append(merged)
    return out


def upstream_system(checkout, archive):
    revision = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != UPSTREAM_COMMIT:
        raise ValueError(f"expected upstream commit {UPSTREAM_COMMIT}, got {revision}")
    sys.path.insert(0, str(checkout.resolve() / "prover"))
    from rules import parserules

    system = parserules(str(archive), False)
    if system.full or not system.rev:
        raise ValueError("expected right-end rules reversed by the published parser")
    return system


def check_upstream(system, matrices, arctic, peak):
    """Feed the generated coefficients directly to the published proof checker."""
    import numpy as np
    from arctic import ArcticDecoder
    from natural import NaturalDecoder

    d = len(next(iter(matrices.values()))) - 1
    args = (system.full, system.symbols, {}, d)
    if arctic:
        # The upstream arctic format encodes minus infinity as 0 and finite n as n+1.
        decoder = ArcticDecoder(*args, peak+1, 0, True, True)
    else:
        decoder = NaturalDecoder(*args, peak, True, True)
    values = {}
    for symbol in system.symbols:
        dense = np.zeros((d, d+1), dtype=np.int64)
        for i, row in enumerate(matrices[symbol[0]][:-1]):
            for j, value in row.items():
                dense[i, j] = value + int(arctic)
        values[symbol] = dense[:, :d], dense[:, d]

    removed = decoder.check(system, values)
    if set(removed) != {r for r in system.rules if r.strict}:
        raise ValueError("the published checker did not remove every end rule")
    return len(removed)


def check(labels, archive=None, upstream=None):
    p, phases = centers(labels)
    indices = registers(p, phases)
    letters = interpretation(p, phases, indices)
    system = rules(labels)
    if archive is not None:
        archived = []
        for line in archive.read_text().splitlines():
            left, arrow, right = line.split()
            archived.append((tuple(left), arrow, tuple(right)))
        if archived != system:
            raise ValueError(f"generated rules differ from {archive}")
        system = archived
    reference = upstream_system(upstream, archive) if upstream is not None else None

    print(f"period {''.join(map(str, labels))}, denominator {p}, phases {phases}, "
          f"dimension {len(indices)+1}, rules {len(system)}")
    for arctic in (False, True):
        matrices = {key: matrix(rows, arctic) for key, rows in letters.items()}
        input_peak = max(value for mat in matrices.values() for row in mat for value in row.values())
        peak = input_peak
        if arctic:
            # Top termination requires a finite first offset or first diagonal entry on every letter.
            assert all(0 in mat[0] or len(indices)+1 in mat[0] for mat in matrices.values())
        def evaluate(word):
            nonlocal peak
            # Grow the composed word in the published encoder's reversed order.
            result = matrices[word[-1]]
            for token in reversed(word[:-1]):
                result = compose(result, matrices[token], arctic)
                peak = max(peak, max(v for row in result for v in row.values()))
            return result

        for left, arrow, right in system:
            lhs, rhs = evaluate(left), evaluate(right)
            for a, b in zip(lhs[:-1], rhs[:-1]):
                for col, val in b.items():
                    assert col in a and a[col] >= val
                    if arctic and arrow == "->|":
                        assert a[col] > val
            if arrow == "->|":
                offset = len(indices)+1
                assert lhs[0].get(offset, 0) == rhs[0].get(offset, 0) + 3
        report = (f"  {'arctic' if arctic else 'natural'}: all component comparisons pass; "
                  f"largest finite letter/prefix entries {input_peak}/{peak}")
        if reference is not None:
            count = check_upstream(reference, matrices, arctic, peak)
            report += f"; upstream checker removed all {count} end rules"
        print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="01", help="nonempty binary period")
    parser.add_argument("--rules", type=Path, help="also compare against an archived character-based rule file")
    parser.add_argument("--upstream", type=Path, help="also run the pinned prover's dense proof checkers (requires --rules and NumPy)")
    args = parser.parse_args()
    if not args.word or set(args.word) - {"0", "1"}:
        parser.error("period must be a nonempty binary word")
    if args.upstream is not None and args.rules is None:
        parser.error("--upstream requires --rules")
    check(list(map(int, args.word)), args.rules, args.upstream)
