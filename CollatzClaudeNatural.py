"""Independent Z3 cross-check of the natural affine interpretation in board §6.

Use --only zero or --only one for the one-rule controls. Width parameters
count allowed values including zero, as in the cited command-line prover.
A satisfying assignment is replayed with ordinary Python integer arithmetic.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations_with_replacement, product
import json
from math import gcd
import re
import subprocess
import time

from CollatzMatrixCases import aligned_rules, phase_rules


def _matrix(rows, columns, make):
    return [[make(i, j) for j in range(columns)] for i in range(rows)]


class NaturalEncoding:
    """Every named form is bounded; the calculation before each bound is exact."""

    def __init__(self, rules, dimension, result_width, input_width, reduce_markers=False):
        self.rules = rules
        self.d = dimension
        self.width = result_width
        self.input_width = input_width
        self.entry_bits = (result_width - 1).bit_length()
        # At most d products of two entries and one affine offset.
        largest = dimension * (result_width - 1)**2 + result_width - 1
        self.wide_bits = largest.bit_length()
        self.lines = ["(set-logic QF_BV)"]
        self.forms = {}
        self.letters = sorted(set("".join(l + r for l, r, _ in rules)))
        # The last column is the affine offset, including for both end markers.
        for letter in self.letters:
            self.forms[letter] = self._form(letter, input_width)
        if reduce_markers:
            if rules in [aligned_rules(s) for s in ("both", "zero", "one")]:
                inner_marker, outer_markers = "c", ("d",)
            elif rules in [phase_rules(s) for s in ("both", "zero", "one")]:
                inner_marker, outer_markers = "C", ("D", "E")
            else:
                raise ValueError("marker reductions require a known system")
            # In both systems the inner marker only ends reversed normalization
            # words, on both sides. Its linear part can be zeroed. Outer markers
            # occur only at the start of boundary words; all nonfirst rows can
            # be zeroed. Subtracting the common minimum of their first offsets
            # leaves every boundary comparison unchanged and relaxes all caps.
            zero = f"(_ bv0 {self.entry_bits})"
            for i in range(dimension):
                for j in range(dimension):
                    self._assert(f"(= {self.forms[inner_marker][i][j]} {zero})")
                if i:
                    for mark in outer_markers:
                        for name in self.forms[mark][i]:
                            self._assert(f"(= {name} {zero})")
            offsets = [f"(= {self.forms[mark][0][-1]} {zero})" for mark in outer_markers]
            self._assert(offsets[0] if len(offsets) == 1 else f"(or {' '.join(offsets)})")
        strict = []
        for left, right, may_be_strict in rules:
            # The published parser reverses every rule when it sees a
            # right-end strict rule. Prefixes in this order receive caps.
            lhs, rhs = self._word(left[::-1]), self._word(right[::-1])
            for i in range(dimension):
                for j in range(dimension + 1):
                    self._assert(f"(bvuge {lhs[i][j]} {rhs[i][j]})")
            if may_be_strict:
                strict.append(f"(bvugt {lhs[0][-1]} {rhs[0][-1]})")
        self._assert(f"(or {' '.join(strict)})")

    def _assert(self, condition):
        self.lines.append(f"(assert {condition})")

    def _form(self, word, width):
        def entry(i, j):
            var = f"x_{word}_{i}_{j}"
            self.lines.append(f"(declare-const {var} (_ BitVec {self.entry_bits}))")
            if width < 2**self.entry_bits:
                self._assert(f"(bvult {var} (_ bv{width} {self.entry_bits}))")
            return var
        return _matrix(self.d, self.d+1, entry)

    def _wide(self, x):
        return f"((_ zero_extend {self.wide_bits-self.entry_bits}) {x})"

    def _word(self, word):
        if word not in self.forms:
            outer = self._word(word[:-1])
            inner = self.forms[word[-1]]
            form = self._form(word, self.width)
            for i in range(self.d):
                for j in range(self.d+1):
                    terms = [f"(bvmul {self._wide(outer[i][k])} {self._wide(inner[k][j])})"
                             for k in range(self.d)]
                    if j == self.d:
                        terms.append(self._wide(outer[i][-1]))
                    total = terms[0] if len(terms) == 1 else f"(bvadd {' '.join(terms)})"
                    self._assert(f"(= {self._wide(form[i][j])} {total})")
            self.forms[word] = form
        return self.forms[word]

    def letter_values(self):
        return [x for c in self.letters for row in self.forms[c] for x in row]

    def validate(self, assignment):
        """Replay in unbounded natural numbers, checking every reversed prefix."""
        d = self.d
        forms = {c: [[assignment[x] for x in row] for row in self.forms[c]]
                 for c in self.letters}
        for form in forms.values():
            if any(not 0 <= v < self.input_width for row in form for v in row):
                raise ValueError("letter entry out of bounds")

        def evaluate(word):
            # Homogeneous-coordinate product, independently of the SMT emitter.
            current = _matrix(d+1, d+1, lambda i, j: int(i == j))
            for c in reversed(word):
                factor = forms[c] + [[0]*d + [1]]
                current = _matrix(d+1, d+1, lambda i, j: sum(
                    current[i][k] * factor[k][j] for k in range(d+1)))
                if any(v >= self.width for row in current[:d] for v in row):
                    raise ValueError("composed prefix exceeds result width")
            return current

        strictly_decreasing = []
        for left, right, strict in self.rules:
            lhs, rhs = evaluate(left), evaluate(right)
            if any(l < r for lrow, rrow in zip(lhs, rhs) for l, r in zip(lrow, rrow)):
                raise ValueError(f"rule is not weakly oriented: {left} -> {right}")
            if strict and lhs[0][-1] > rhs[0][-1]:
                strictly_decreasing.append(left)
        if not strictly_decreasing:
            raise ValueError("no strict rule decreases")
        return strictly_decreasing


def _check(encoding, timeout_ms, marker_rows=None):
    extra = []
    for marker, row in (marker_rows or {}).items():
        for name, value in zip(encoding.forms[marker][0][:-1], row):
            extra.append(f"(assert (= {name} (_ bv{value} {encoding.entry_bits})))")
    smt = "\n".join([*encoding.lines, *extra, f"(set-option :timeout {timeout_ms})",
                     "(check-sat)"]) + "\n"
    started = time.monotonic()
    with subprocess.Popen(["z3", "-in"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        proc.stdin.write(smt)
        proc.stdin.flush()
        status = proc.stdout.readline().strip()
        if status == "sat":
            names = ' '.join(encoding.letter_values())
            proc.stdin.write(f"(get-value ({names}))\n")
        elif status == "unknown":
            proc.stdin.write("(get-info :reason-unknown)\n")
        proc.stdin.write("(exit)\n")
        proc.stdin.flush()
        response = proc.stdout.read()
        exit_code = proc.wait()
    if exit_code or status not in {"sat", "unsat", "unknown"}:
        raise RuntimeError(f"Z3 returned {exit_code}: {status} {response}")
    result = {"result": status, "seconds": round(time.monotonic()-started, 3)}
    if status == "sat":
        entries = re.findall(r"\((x_\w+) #([bx])([0-9a-fA-F]+)\)", response)
        values = {key: int(value, 2 if radix == 'b' else 16) for key, radix, value in entries}
        if set(values) != set(encoding.letter_values()):
            raise ValueError("incomplete model from Z3")
        result["strict_rules"] = encoding.validate(values)
        result["model_verified"] = True
    elif status == "unknown":
        result["reason"] = response.strip()
    return result


def run(dimension=2, result_width=4, only="both", timeout_ms=60000, input_width=None,
        reduce_markers=False, split_marker=False, jobs=1, system="aligned"):
    if input_width is None:
        input_width = result_width
    if dimension < 1 or result_width < 2 or not 1 <= input_width <= result_width:
        raise ValueError("expected d >= 1, rw >= 2, and 1 <= iw <= rw")
    if timeout_ms < 1 or jobs < 1:
        raise ValueError("jobs and timeout must be positive")
    if system == "phase":
        rules = phase_rules(only)
    elif system == "aligned":
        rules = aligned_rules(only)
    else:
        raise ValueError(f"unknown rule system: {system}")
    encoding = NaturalEncoding(rules, dimension, result_width, input_width,
                               reduce_markers or split_marker)
    result = {"semiring": "natural", "system": system, "dimension": dimension,
              "result_width": result_width, "input_width": input_width, "only": only,
              "timeout_ms": timeout_ms}
    if not split_marker:
        if reduce_markers:
            result["reduce_markers"] = True
        return dict(result, **_check(encoding, timeout_ms))

    # After the marker reduction the only live part of outer symbol d is a
    # nonzero row lambda. Conjugating the other matrices by a permutation
    # and permuting their offsets and lambda's columns simply relabels the
    # inner coordinates. Dividing lambda by its gcd divides every surviving
    # coefficient of a d-prefix by that gcd. Both operations preserve all
    # comparisons and prefix caps, so sorted primitive rows are exhaustive.
    if system == "aligned":
        rows = [r for r in combinations_with_replacement(range(input_width), dimension)
                if gcd(*r) == 1]
        assignments = [{"d": row} for row in rows]
    else:
        # A shared permutation of the internal axes reorders both marker
        # rows together. Retain every multiset of column pairs, including
        # all zeros; unequal marker offsets can contribute strictness.
        columns = product(range(input_width), repeat=2)
        rows = list(combinations_with_replacement(columns, dimension))
        assignments = [dict(zip(("D", "E"), zip(*row))) for row in rows]
    started = time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        checks = list(pool.map(lambda fixed: _check(encoding, timeout_ms, fixed), assignments))
    counts = Counter(x["result"] for x in checks)
    result.update(split_marker=True, jobs=jobs, branch_counts=dict(counts),
                  seconds=round(time.monotonic()-started, 3))
    if counts["sat"]:
        index = next(i for i, x in enumerate(checks) if x["result"] == "sat")
        result.update(result="sat", marker_row=rows[index],
                      strict_rules=checks[index]["strict_rules"], model_verified=True)
    elif counts["unknown"]:
        result.update(result="unknown", unresolved=[
            {"row": r, "reason": x["reason"]} for r, x in zip(rows, checks)
            if x["result"] == "unknown"])
    else:
        result["result"] = "unsat"
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimension", type=int, default=2)
    parser.add_argument("--result-width", type=int, default=4)
    parser.add_argument("--input-width", type=int)
    parser.add_argument("--only", choices=["both", "zero", "one"], default="both")
    parser.add_argument("--system", choices=["aligned", "phase"], default="aligned")
    parser.add_argument("--reduce-markers", action="store_true",
                        help="normalize entries at the boundary markers")
    parser.add_argument("--split-marker", action="store_true",
                        help="split by the sorted primitive row (aligned) or paired columns (phase)")
    parser.add_argument("--jobs", type=int, default=1, help="parallel marker branches")
    parser.add_argument("--timeout-ms", type=int, default=60000,
                        help="Z3 time limit per query or per marker branch")
    print(json.dumps(run(**vars(parser.parse_args()))))
