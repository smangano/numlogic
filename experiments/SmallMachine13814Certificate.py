"""Replay the matrix-to-counter example in notes/13814-discovery.md.

Python 3.10+, standard library only. An optional --candidate checks a fresh
SAT model against all rules without assuming it has the archived entries.
"""
import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "claude" / "review" / "checks"
sys.path[:0] = [str(CHECKS), str(ROOT / "claude" / "machines")]
from arctic_check_13814 import check_rules, mv, phi, rm
from door_13814 import D, tick
from srs_13814 import F, LOCK, P, V, W, tick_word, word


def expect(actual, wanted, where):
    if actual != wanted:
        raise ValueError(f"{where}: got {actual}, expected {wanted}")


def check_certificate(cert):
    # Never let a solver's choice of omitted rules or strictness flags
    # decide what this replay requires.
    n = cert["D"]
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive integer matrix dimension")
    matrices = cert["M"]
    expect(set(matrices), set("01ABC"), "matrix alphabet")
    expect(len(cert["u"]), 6, "phase count")
    rows = [*cert["u"], cert["v"]]
    for letter, matrix in matrices.items():
        expect(len(matrix), n, f"matrix {letter} height")
        rows.extend(matrix)
    for row in rows:
        expect(len(row), n, "row length")
        if any(a is not None and (type(a) is not int or a < 0) for a in row):
            raise ValueError("Weights must be nonnegative integers or null")
    strict = {(i, "V") for i in range(6)}
    weak = {(i, "W") for i in range(6)}
    ok, found = check_rules(cert, weak, strict)
    expect(ok, True, "rule inequalities including strict V")
    # A word can gain high padding when matching a five-bit block.
    # This identity makes the score independent of that choice.
    expect(mv(matrices["0"], cert["v"]), cert["v"], "padding at the high end")
    print("Strict locks:", " ".join(f"{lab}{i}" for i, lab in found))


def row_text(row):
    return "(" + ", ".join("-inf" if x is None else str(x) for x in row) + ")"


def worked_example(cert):
    matrices, start = cert["M"], cert["u"]
    for i, bits, j, label in LOCK:
        row = start[i]
        for bit in bits:
            row = rm(row, matrices[bit])
        cost = int(label == "V")
        expected = [None if a is None else a + cost for a in start[j]]
        expect(row, expected, (i, label, bits))
    print("All 12 lock rows have the claimed exact offsets.")

    # One integer, with its cut at three different depths.
    u2 = 4
    u1 = W[2] + 32 * u2
    u0 = V[0] + 32 * u1
    x = P[0] + 32 * u0
    expect((x, u0, u1, u2), (159485, 4983, 155, 4), "cuts")
    expect(word(u0), "11101" "11011" "001", "low-first bits")
    print("Consuming", word(u0), "low bit first")
    row = start[0]
    print(" 0  - ", row_text(row))
    for n, bit in enumerate(word(u0), 1):
        row = rm(row, matrices[bit])
        print(f"{n:2}  {bit} ", row_text(row))
    for i, u, score in [(0, u0, 3), (2, u1, 2), (5, u2, 2)]:
        expect((phi(cert, i, u), D(i, u)), (score, score), (i, u))
        print(f"phase {i}, remainder {u}: matrix = counter = {score}")
    expect(tick_word(5, word(4)), (0, "0101"), "rewritten tick")
    i, u = tick(5, 4)
    expect((i, u), (0, 10), "integer tick")
    expect((phi(cert, i, u), D(i, u)), (0, 0), "exceptional jump")
    restored = P[1] + 32 * (V[1] + 32 * (W[3] + 32 * 10))
    expect((F(x), restored), (357674, 357674), "restored tick")
    print(f"One tick: {x} -> {restored}, inner remainder 4 -> {u}, defects 2 -> 0.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, help="fresh JSON certificate")
    args = parser.parse_args()
    cert = json.loads((CHECKS / "arctic_cert_13814.json").read_text())
    check_certificate(cert)
    worked_example(cert)
    for i in range(6):
        for u in range(1 << 13):
            expect(phi(cert, i, u), D(i, u), (i, u))
    print("Archived score equals the counter on all 49,152 phase/remainder pairs.")
    if args.candidate:
        other = json.loads(args.candidate.read_text())
        print("Fresh candidate")
        check_certificate(other)
        print("Same matrices and endpoints as archive:",
              all(other[k] == cert[k] for k in ("M", "u", "v")))


if __name__ == "__main__":
    main()
