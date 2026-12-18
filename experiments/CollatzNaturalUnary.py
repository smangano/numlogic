"""Cardinality encoding of a fixed natural marker row using Z3.

Width W means that a scalar has W-1 Boolean threshold bits. For natural
x,y, the product xy counts the pairs (a,b) with 1<=a<=x and 1<=b<=y.
The capped dot product is therefore one cardinality equality.
This checks one branch of CollatzClaudeNatural.py --split-marker. For
example: python3 experiments/CollatzNaturalUnary.py --row 1 1 3 --width 8.
"""
import argparse
import json
import re
import subprocess
import time

from CollatzClaudeNatural import NaturalEncoding
from CollatzMatrixCases import aligned_rules


def check(row, width, only, timeout_ms):
    if width < 2 or not row or any(not 0 <= x < width for x in row) or timeout_ms < 1:
        raise ValueError("require width >= 2, a row with entries in [0,width), and positive timeout")
    d = len(row)
    cap = width - 1
    forms = {}
    lines = ["(set-logic QF_FD)", f"(set-option :timeout {timeout_ms})"]

    def require(expression):
        lines.append(f"(assert {expression})")

    def cardinality(op, bound, terms):
        return f"((_ {op} {bound} {' '.join(['1'] * len(terms))}) {' '.join(terms)})"

    def entry(word, i, j):
        bits = [f"{word}_{i}_{j}_{n}" for n in range(cap)]
        for bit in bits:
            lines.append(f"(declare-const {bit} Bool)")
        for lo, hi in zip(bits, bits[1:]):
            require(f"(=> {hi} {lo})")
        if (word == "c" and j != d) or (word == "d" and (i != 0 or j == d)):
            for bit in bits:
                require(f"(not {bit})")
        return bits

    def word(value):
        if value in forms:
            return forms[value]
        output = [[entry(value, i, j) for j in range(d + 1)] for i in range(d)]
        forms[value] = output
        if len(value) > 1:
            s, t = word(value[:-1]), word(value[-1])
            for i in range(d):
                for j in range(d + 1):
                    terms = []
                    for k in range(d):
                        for a, u in enumerate(s[i][k], start=1):
                            for b, v in enumerate(t[k][j], start=1):
                                if a*b > cap:
                                    require(f"(or (not {u}) (not {v}))")
                                else:
                                    terms.append(f"(and {u} {v})")
                    if j == d:
                        terms.extend(s[i][-1])
                    terms.extend(f"(not {bit})" for bit in output[i][j])
                    require(cardinality("pbeq", cap, terms))
        return output

    def compare(x, y, strict):
        return cardinality("pbge", cap + int(strict), x + [f"(not {bit})" for bit in y])

    rules = aligned_rules(only)
    choices = []
    for left, right, strict in rules:
        lhs, rhs = word(left[::-1]), word(right[::-1])
        for i in range(d):
            for j in range(d+1):
                require(compare(lhs[i][j], rhs[i][j], False))
        if strict:
            choices.append(compare(lhs[0][-1], rhs[0][-1], True))
    require(f"(or {' '.join(choices)})")
    for value, bits in zip(row, forms["d"][0]):
        for n, bit in enumerate(bits):
            require(bit if n < value else f"(not {bit})")
    lines.append("(check-sat)")
    started = time.monotonic()
    with subprocess.Popen(["z3", "-in"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        proc.stdin.write("\n".join(lines) + "\n")
        proc.stdin.flush()
        status = proc.stdout.readline().strip()
        letters = sorted(c for c in forms if len(c) == 1)
        names = [key for c in letters for r in forms[c] for bits in r for key in bits]
        if status == "sat":
            proc.stdin.write("(get-value (" + " ".join(names) + "))\n")
        elif status == "unknown":
            proc.stdin.write("(get-info :reason-unknown)\n")
        proc.stdin.write("(exit)\n")
        proc.stdin.flush()
        response = proc.stdout.read()
        if proc.wait() or status not in {"sat", "unsat", "unknown"}:
            raise RuntimeError(f"Z3 returned {status} {response}")
    result = {"semiring": "natural", "encoding": "unary", "row": row, "width": width,
              "only": only, "timeout_ms": timeout_ms, "result": status,
              "seconds": round(time.monotonic()-started, 3)}
    if status == "unknown":
        result["reason"] = response.strip()
    elif status == "sat":
        decoded = dict(re.findall(r"\((\w+) (true|false)\)", response))
        if set(names) != set(decoded):
            raise RuntimeError("incomplete threshold assignment")
        raw = NaturalEncoding(rules, d, width, width)
        values = {raw.forms[c][i][j]: sum(decoded[b] == "true" for b in forms[c][i][j])
                  for c in letters for i in range(d) for j in range(d+1)}
        if tuple(values[key] for key in raw.forms["d"][0][:-1]) != tuple(row):
            raise RuntimeError("invalid marker row")
        result["strict_rules"] = raw.validate(values)
        result["model_verified"] = True
    return result


if __name__ == "__main__":
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("--row", type=int, nargs="+", required=True)
    cmd.add_argument("--width", type=int, default=8)
    cmd.add_argument("--only", choices=("both", "zero", "one"), default="both")
    cmd.add_argument("--timeout-ms", type=int, default=180000)
    print(json.dumps(check(**vars(cmd.parse_args()))))
