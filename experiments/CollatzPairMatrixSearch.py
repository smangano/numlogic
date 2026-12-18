"""Search for monotone natural affine matrix rankings of the aligned-pair rules.

Run `python3 experiments/CollatzPairMatrixSearch.py --suite` with the Z3 executable on PATH.
The default problem uses u=(y-1)/2, where y is the current positive odd
Collatz state. Symbol B_i appends octal digit i and C_j appends radix-9
digit j. An end marker remembers the preceding label. The initial phase
is 0. In coordinates u the two pair updates are
8q+4 -> 9q+5 (label 1) and 8q+5 -> 9q+6 (label 0).

Coefficientwise orientation of every rule in either reading direction is
sufficient for weak decrease on canonical words. We ask for strict
decrease on at least one of the legal phase transitions 01, 00, 10.
All other digit and phase rules can be weak. Terms are ordinary natural
vectors; --encoding bv represents the bounded coefficients and all
intermediate products exactly, with no wraparound.
"""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import time


class Arithmetic:
    def __init__(self, encoding, dimension, max_entry):
        self.encoding = encoding
        self.dimension = dimension
        self.max_entry = max_entry
        # A rule side has at most three symbols. Bound entries of a
        # three-symbol product and its affine offset recursively.
        bound = 1
        for _ in range(3):
            bound = max_entry * (dimension * bound + 1)
        self.bits = max(bound.bit_length(), 1)
        self.constraints = []

    def number(self, value):
        return f"(_ bv{value} {self.bits})" if self.encoding == "bv" else str(value)

    def variable(self, name, lower, upper):
        sort = f"(_ BitVec {self.bits})" if self.encoding == "bv" else "Int"
        self.constraints.append(f"(declare-const {name} {sort})")
        self.require(self.ge(name, self.number(lower)))
        self.require(self.ge(self.number(upper), name))
        return name

    def require(self, constraint):
        self.constraints.append(f"(assert {constraint})")

    def ge(self, left, right):
        return f"({'bvuge' if self.encoding == 'bv' else '>='} {left} {right})"

    def gt(self, left, right):
        return f"({'bvugt' if self.encoding == 'bv' else '>'} {left} {right})"

    def add(self, terms):
        zero = self.number(0)
        nonzero = [term for term in terms if term != zero]
        if not nonzero:
            return zero
        if len(nonzero) == 1:
            return nonzero[0]
        op = "bvadd" if self.encoding == "bv" else "+"
        return f"({op} {' '.join(nonzero)})"

    def multiply(self, coefficient, argument):
        zero, one = self.number(0), self.number(1)
        if zero in (coefficient, argument):
            return zero
        if coefficient == one:
            return argument
        if argument == one:
            return coefficient
        if self.encoding == "bv":
            return f"(bvmul {coefficient} {argument})"
        if coefficient.isdigit() or argument.isdigit():
            return f"(* {coefficient} {argument})"
        # Keep integer formulas in linear arithmetic by case splitting
        # on the bounded outer coefficient.
        alternatives = []
        for k in range(1, self.max_entry + 1):
            product = argument if k == 1 else f"(* {k} {argument})"
            alternatives.append(f"(ite (= {coefficient} {k}) {product} 0)")
        return self.add(alternatives)


class Interpretation:
    def __init__(self, dimension, bound, radix, direction, encoding, numeric=False):
        self.dimension = dimension
        self.radix = radix
        self.reverse = direction == "reverse"
        self.arith = Arithmetic(encoding, dimension, max(8, radix, bound) if numeric else bound)
        self.matrices = {}
        self.offsets = {}
        self.compositions = {}
        binary = [f"B{i}" for i in range(8)]
        other = [f"C{i}" for i in range(radix)]
        # The terminal in the reading order has no right context, so it
        # denotes a constant vector. All other symbols are strictly
        # monotone in coordinate 0 (their [0,0] entry is positive).
        terminals = {"L"} if self.reverse else {"P0", "P1"}
        for x in binary + other + ["P0", "P1", "L"]:
            matrix = []
            for i in range(dimension):
                row = []
                for j in range(dimension):
                    name = f"m_{x}_{i}_{j}"
                    if x in terminals:
                        value = self.arith.number(0)
                    elif numeric:
                        slope = 8 if x in binary else radix if x in other else 1
                        value = self.arith.number(slope)
                    else:
                        value = self.arith.variable(name, int(i == j == 0), bound)
                    row.append(value)
                matrix.append(row)
            self.matrices[x] = matrix
            self.offsets[x] = [self.arith.variable(f"v_{x}_{i}", 0, bound)
                               for i in range(dimension)]

    def compose(self, word):
        word = tuple(reversed(word)) if self.reverse else tuple(word)
        if word in self.compositions:
            return self.compositions[word]
        n, arith = self.dimension, self.arith
        matrix = [[arith.number(int(i == j)) for j in range(n)] for i in range(n)]
        offset = [arith.number(0)] * n
        for x in reversed(word):
            outer = self.matrices[x]
            new_matrix = [[arith.add(arith.multiply(outer[i][k], matrix[k][j])
                                     for k in range(n))
                           for j in range(n)] for i in range(n)]
            new_offset = [arith.add([self.offsets[x][i]] +
                                    [arith.multiply(outer[i][k], offset[k]) for k in range(n)])
                          for i in range(n)]
            matrix, offset = new_matrix, new_offset
        self.compositions[word] = matrix, offset
        return matrix, offset

    def orient(self, source, target):
        a, b = self.compose(source)
        c, d = self.compose(target)
        left = [x for row in a for x in row] + b
        right = [x for row in c for x in row] + d
        for x, y in zip(left, right):
            if x != y:
                self.arith.require(self.arith.ge(x, y))
        return self.arith.gt(b[0], d[0])

    def encode(self, timeout_ms):
        radix = self.radix
        for i in range(8):
            for j in range(radix):
                q, r = divmod(radix * i + j, 8)
                self.orient([f"B{i}", f"C{j}"], [f"C{q}", f"B{r}"])
        for j in range(radix):
            digits = ["B1", "B0"] if j == 8 else [f"B{j}"]
            self.orient(["L", f"C{j}"], ["L"] + digits)
        # radix 7 is the contracting regression system.
        change = 1 if radix == 9 else -1
        strict = []
        for d, phase, following in [(4, 0, 1), (5, 0, 0), (5, 1, 0)]:
            strict.append(self.orient([f"B{d}", f"P{phase}"],
                                      [f"C{d + change}", f"P{following}"]))
        self.arith.require(f"(or {' '.join(strict)})")
        logic = "QF_BV" if self.arith.encoding == "bv" else "QF_LIA"
        lines = [f"(set-logic {logic})", f"(set-option :timeout {timeout_ms})",
                 *self.arith.constraints, "(check-sat)"]
        return "\n".join(lines) + "\n"


def query(smt):
    if shutil.which("z3") is None:
        raise SystemExit("This experiment requires the z3 executable on PATH.")
    result = subprocess.run(["z3", "-in"], input=smt, text=True, capture_output=True, check=True)
    return result.stdout.strip()


def solve(smt, get_model=False):
    started = time.monotonic()
    output = query(smt)
    elapsed = time.monotonic() - started
    if output not in {"sat", "unsat", "unknown"}:
        raise RuntimeError(f"unexpected solver output: {output}")
    if get_model and output == "sat":
        print(query(smt + "(get-model)\n"))
    return output, elapsed


def experiment(radix, direction, dimension, bound, encoding, timeout_ms, numeric=False,
               save=None, get_model=False):
    interp = Interpretation(dimension, bound, radix, direction, encoding, numeric)
    smt = interp.encode(timeout_ms)
    if save:
        Path(save).write_text(smt)
    result, seconds = solve(smt, get_model)
    print(f"{radix=} {direction=} {dimension=} {bound=} {encoding=} {numeric=}: "
          f"{result} ({seconds:.2f} s)", flush=True)
    return result


def physical_control():
    # 01 maps w to (81w+8)/64. A linear expression Aw+B whose value
    # is multiplied by 81/64 must satisfy 8A=17B. Synthesize both
    # coefficients with primitive-sized bounds, then verify the identity
    # universally by asking for a counterexample.
    source = """(set-logic QF_LIA)
(declare-const A Int)
(declare-const B Int)
(assert (and (<= 1 A) (<= A 17) (<= 1 B) (<= B 8) (= (* 8 A) (* 17 B))))
(check-sat)
(get-value (A B))
"""
    witness = query(source)
    match = re.fullmatch(r"sat\s+\(\(A (\d+)\)\s*\(B (\d+)\)\)", witness)
    if match is None:
        raise RuntimeError(f"missing alternating-pair coefficients: {witness}")
    a, b = map(int, match.groups())
    check = f"""(set-logic QF_LIA)
(declare-const w Int)
(declare-const v Int)
(declare-const z Int)
(assert (and (>= w 3) (= (* 8 v) (* 9 w)) (= (* 8 z) (+ (* 9 v) 1))))
(assert (distinct (* 64 (+ (* {a} z) {b})) (* 81 (+ (* {a} w) {b}))))
(check-sat)
"""
    verified = solve(check)[0]
    print(f"periodic 01 control: A={a}, B={b}, identity counterexample {verified}", flush=True)
    if verified != "unsat":
        raise RuntimeError("unexpected outcome for alternating-pair control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radix", type=int, choices=[7, 9], default=9)
    parser.add_argument("--direction", choices=["forward", "reverse"], default="forward")
    parser.add_argument("--dimension", type=int, default=2)
    parser.add_argument("--bound", type=int, default=1)
    parser.add_argument("--encoding", choices=["lia", "bv"], default="bv")
    parser.add_argument("--timeout-ms", type=int, default=60000)
    parser.add_argument("--numeric", action="store_true",
                        help="fix scalar slopes to the place values; use for the contracting control")
    parser.add_argument("--smt", help="write the generated SMT-LIB file")
    parser.add_argument("--model", action="store_true", help="also print a satisfying model")
    parser.add_argument("--suite", action="store_true", help="run controls and both reading directions")
    args = parser.parse_args()
    if min(args.dimension, args.bound, args.timeout_ms) < 1:
        parser.error("dimension, bound and timeout must be positive")
    if args.numeric and args.dimension != 1:
        parser.error("numeric control requires dimension one")
    if args.suite:
        physical_control()
        if experiment(7, "reverse", 1, 8, args.encoding, args.timeout_ms, numeric=True) != "sat":
            raise RuntimeError("unexpected outcome for the contracting control")
        for dimension, bound in [(1, 4), (2, 1), (2, 2), (3, 1)]:
            for direction in ["forward", "reverse"]:
                experiment(9, direction, dimension, bound, args.encoding, args.timeout_ms)
    else:
        experiment(args.radix, args.direction, args.dimension, args.bound, args.encoding,
                   args.timeout_ms, args.numeric, args.smt, args.model)


if __name__ == "__main__":
    main()
