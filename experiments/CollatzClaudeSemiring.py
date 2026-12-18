"""Z3 cross-check of the finite tropical and arctic top-termination templates.

The CLI width counts the infinite element. Finite values are 0..width-2.
Internally binary bit vectors store the *ordered* indices: minus infinity
is 0 in the arctic encoding and plus infinity is width-1 in the tropical.
No clauses or matrix routines from the reference SAT encoder are used.
"""

import argparse
from functools import reduce
from itertools import chain
from pathlib import Path

from CollatzMatrixCases import aligned_rules
from CollatzPairMatrixSearch import solve


class SemiringSearch:
    def __init__(self, semiring, dimension, width, reduce_markers=False):
        if semiring not in {"tropical", "arctic"} or dimension < 1 or width < 2:
            raise ValueError("choose a semiring, positive dimension, and width >= 2")
        self.tropical = semiring == "tropical"
        self.dimension = dimension
        self.width = width
        self.reduce_markers = reduce_markers
        self.bits = (width-1).bit_length()
        self.sort = f"(_ BitVec {self.bits})"
        self.infinity = self.literal(width-1 if self.tropical else 0)
        self.max_finite = self.literal(width-2 if self.tropical else width-1)
        self.lines = []
        self.words = {}
        self.products = {}
        self.sums = {}

    def literal(self, i):
        return f"(_ bv{i} {self.bits})"

    def require(self, formula):
        self.lines.append(f"(assert {formula})")

    def temp(self, formula):
        name = f"t{len(self.lines)}"
        self.lines.append(f"(define-fun {name} () {self.sort} {formula})")
        return name

    def variable(self, name):
        self.lines.append(f"(declare-const {name} {self.sort})")
        if self.width != 2**self.bits:
            self.require(f"(bvule {name} {self.literal(self.width-1)})")
        return name

    def scalar_product(self, x, y):
        if self.infinity in (x, y):
            return self.infinity
        key = tuple(sorted((x, y)))
        if key in self.products:
            return self.products[key]
        infinite = f"(or (= {x} {self.infinity}) (= {y} {self.infinity}))"
        # Under the finite guard all three subtractions are nonnegative.
        # Constrain each product even if a later minimum or maximum hides it.
        addend = y if self.tropical else f"(bvsub {y} {self.literal(1)})"
        self.require(f"(or {infinite} (bvule {addend} (bvsub {self.max_finite} {x})))")
        result = self.temp(f"(ite {infinite} {self.infinity} (bvadd {x} {addend}))")
        self.products[key] = result
        return result

    def scalar_sum(self, x, y):
        if x == self.infinity:
            return y
        if y == self.infinity:
            return x
        if x == y:
            return x
        key = tuple(sorted((x, y)))
        if key not in self.sums:
            op = "bvule" if self.tropical else "bvuge"
            self.sums[key] = self.temp(f"(ite ({op} {x} {y}) {x} {y})")
        return self.sums[key]

    def word(self, w):
        if w in self.words:
            return self.words[w]
        d = self.dimension
        if len(w) == 1:
            # Each row contains the matrix coefficients, then its affine offset.
            affine = [[self.symbol_entry(w, i, j) for j in range(d+1)]
                      for i in range(d)]
            self.require(f"(or (distinct {affine[0][0]} {self.infinity})"
                         f" (distinct {affine[0][d]} {self.infinity}))")
        else:
            outer, inner = self.word(w[:-1]), self.word(w[-1])
            affine = []
            for i in range(d):
                row = []
                for j in range(d+1):
                    terms = [self.scalar_product(outer[i][k], inner[k][j])
                             for k in range(d)]
                    if j == d:
                        terms.append(outer[i][d])
                    row.append(reduce(self.scalar_sum, terms))
                affine.append(row)
        self.words[w] = affine
        return affine

    def symbol_entry(self, symbol, row, col):
        # For this rule set c only occurs at the inner end, d at the outer end.
        # c can be evaluated on (finite zero, infinity, ...); d needs only
        # its first row because two infinite entries satisfy strict comparison.
        if self.reduce_markers and ((symbol == "c" and col < self.dimension)
                                    or (symbol == "d" and row > 0)):
            return self.infinity
        return self.variable(f"m_{symbol}_{row}_{col}")

    def encode(self, rules, timeout_ms):
        strict_rules = []
        for source, target, eligible in rules:
            left = chain.from_iterable(self.word(source[::-1]))
            right = chain.from_iterable(self.word(target[::-1]))
            strict_entries = []
            for x, y in zip(left, right):
                self.require(f"(bvuge {x} {y})")
                if eligible:
                    strict_entries.append(f"(or (bvugt {x} {y})"
                                          f" (and (= {x} {self.infinity}) (= {y} {self.infinity})))")
            if eligible:
                strict_rules.append(f"(and {' '.join(strict_entries)})")
        self.require(f"(or {' '.join(strict_rules)})")
        return "\n".join(["(set-logic QF_BV)", f"(set-option :timeout {timeout_ms})",
                          *self.lines, "(check-sat)"]) + "\n"


def experiment(semiring, dimension, width, only, timeout_ms, smt=None, strict=None,
               reduce_markers=False):
    enc = SemiringSearch(semiring, dimension, width, reduce_markers)
    rules = aligned_rules(only)
    if strict is not None:
        if only != "both":
            raise ValueError("a distinguished strict branch requires the full rule set")
        chosen = "aaad" if strict == "zero" else "bbbd"
        rules = [(left, right, eligible and left == chosen) for left, right, eligible in rules]
    formula = enc.encode(rules, timeout_ms)
    if smt:
        Path(smt).write_text(formula)
    outcome, seconds = solve(formula)
    branch = f" strict={strict}" if strict else ""
    markers = " reduced-markers" if reduce_markers else ""
    print(f"{semiring} d={dimension} rw={width} only={only}{branch}{markers}: "
          f"{outcome} ({seconds:.2f} s)", flush=True)
    return outcome


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--semiring", choices=["tropical", "arctic"], required=True)
    parser.add_argument("--dimension", type=int, required=True)
    parser.add_argument("--result-width", type=int, required=True)
    parser.add_argument("--only", choices=["zero", "one", "both"], default="both")
    parser.add_argument("--strict", choices=["zero", "one"],
                        help="keep both end rules, requiring this one to be strict")
    parser.add_argument("--reduce-markers", action="store_true",
                        help="use the constant inner marker and one-row outer marker reduction")
    parser.add_argument("--timeout-ms", type=int, default=60000)
    parser.add_argument("--smt", help="also save the generated SMT-LIB formula")
    args = parser.parse_args()
    if args.dimension < 1 or args.result_width < 2 or args.timeout_ms < 1:
        parser.error("require a positive dimension and timeout and a width of at least two")
    if args.strict and args.only != "both":
        parser.error("--strict requires --only both")
    experiment(args.semiring, args.dimension, args.result_width, args.only,
               args.timeout_ms, args.smt, args.strict, args.reduce_markers)


if __name__ == "__main__":
    main()
