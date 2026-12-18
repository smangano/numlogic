"""Aligned-pair rewrite rules in their printed, right-end orientation.

The published top-termination prover reverses both words on every rule
before composing affine maps. Callers perform that reversal themselves.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


UPSTREAM_COMMIT = "8937dfb7de63a927477708b5cbec85d04a2c6cd8"


def aligned_rules(only="both"):
    """Return (source, target, eligible for strict decrease) triples."""
    if only not in {"zero", "one", "both"}:
        raise ValueError("only must be zero, one, or both")
    rules = []
    if only in {"zero", "both"}:
        rules.append(("aaad", "eed", True))
    if only in {"one", "both"}:
        rules.append(("bbbd", "ggd", True))
    rules.extend((source, target, False) for source, target in (
        ("ae", "ea"), ("af", "eb"), ("ag", "fa"),
        ("be", "fb"), ("bf", "ga"), ("bg", "gb"),
        ("ce", "cb"), ("cf", "caa"), ("cg", "cab"),
    ))
    return rules


def phase_rules(only="both"):
    """The repository's radix-8/9 system for isolated ones (84 rules).

    a..h append octal digits, i..q append nonary digits, C is the left
    marker, and D/E are the previous-label 0/1 markers. The incoming
    coordinate is u=w-3. All words are in their printed direction.
    """
    if only not in {"zero", "one", "both"}:
        raise ValueError("only must be zero, one, or both")
    octal, nonary = "abcdefgh", "ijklmnopq"
    rules = []
    for i, b in enumerate(octal):
        for j, c in enumerate(nonary):
            q, r = divmod(9*i+j, 8)
            rules.append((b+c, nonary[q]+octal[r], False))
    for j, c in enumerate(nonary):
        digits = octal[1]+octal[0] if j == 8 else octal[j]
        rules.append(("C"+c, "C"+digits, False))
    if only in {"one", "both"}:
        rules.append((octal[4]+"D", nonary[5]+"E", True))
    if only in {"zero", "both"}:
        rules.extend((octal[5]+p, nonary[6]+"D", True) for p in "DE")
    return rules


def upstream_replay(checkout, semiring, dimension, width, only, timeout,
                    system="aligned", input_width=None, reduce_markers=False):
    """Run Z3 on the original order-encoded SAT instance as a solver-only check."""
    revision = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != UPSTREAM_COMMIT:
        raise ValueError(f"expected upstream commit {UPSTREAM_COMMIT}, got {revision}")
    with tempfile.TemporaryDirectory(prefix="collatz-matrix-") as directory:
        root = Path(directory)
        rules = root / "aligned.srs"
        make_rules = {"aligned": aligned_rules, "phase": phase_rules}[system]
        rules.write_text("".join(
            f"{lhs} {'->|' if strict else '->='} {rhs}\n"
            for lhs, rhs, strict in make_rules(only)
        ))
        width_args = [] if input_width is None else ["-iw", str(input_width)]
        if reduce_markers and system != "aligned":
            raise ValueError("the marker reduction is justified for the 11 aligned rules")
        marker_args = ["-mtop", "d", "-mbot", "c"] if reduce_markers else []
        generated = subprocess.run(
            [sys.executable, str(checkout.resolve() / "prover/main.py"), str(rules),
             "-i", semiring, "-d", str(dimension), "-rw", str(width),
             *width_args, *marker_args, "-any", "-work", "1", "-p"],
            cwd=root, env={**os.environ, "PYTHONHASHSEED": "0", "PYTHONDONTWRITEBYTECODE": "1"},
            text=True, capture_output=True, check=True,
        )
        # The original program prints its banner on stdout before the DIMACS header.
        banner, marker, clauses = generated.stdout.partition("p cnf ")
        if not marker or not banner.startswith("Rewriting system"):
            raise ValueError("missing upstream DIMACS header")
        formula = root / "aligned.cnf"
        formula.write_text(marker + clauses)
        started = time.monotonic()
        try:
            run = subprocess.run(["z3", "-dimacs", str(formula)], check=True,
                                 text=True, capture_output=True, timeout=timeout / 1000)
        except subprocess.TimeoutExpired:
            answer = "timeout"
        else:
            statuses = {"s SATISFIABLE": "sat", "s UNSATISFIABLE": "unsat", "s UNKNOWN": "unknown"}
            answers = [statuses[line] for line in run.stdout.splitlines() if line in statuses]
            if len(answers) != 1:
                raise ValueError(f"unexpected Z3 DIMACS output: {run.stdout[:120]}")
            answer = answers[0]
        return answer, time.monotonic() - started


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Run Z3 on the published encoder's DIMACS.")
    parser.add_argument("--upstream", type=Path, required=True, help="pinned rewriting-collatz checkout")
    parser.add_argument("--semiring", choices=["natural", "tropical", "arctic"], required=True)
    parser.add_argument("--dimension", type=int, required=True)
    parser.add_argument("--result-width", type=int, required=True)
    parser.add_argument("--input-width", type=int, help="optional separate natural coefficient width")
    parser.add_argument("--system", choices=["aligned", "phase"], default="aligned")
    parser.add_argument("--reduce-markers", action="store_true",
                        help="use the original -mtop d -mbot c flags for the aligned system")
    parser.add_argument("--only", choices=["zero", "one", "both"], default="both")
    parser.add_argument("--timeout-ms", type=int, default=60000)
    args = parser.parse_args()
    if args.dimension < 1 or args.result_width < 2 or args.timeout_ms < 1:
        parser.error("dimension and timeout must be positive and result width must be at least two")
    if args.input_width is not None and (args.semiring != "natural" or not 2 <= args.input_width <= args.result_width):
        parser.error("for separate widths use natural with 2 <= input width <= result width")
    result, seconds = upstream_replay(args.upstream, args.semiring, args.dimension,
                                      args.result_width, args.only, args.timeout_ms,
                                      args.system, args.input_width, args.reduce_markers)
    print(f"upstream-cnf {args.system} {args.semiring} d={args.dimension} "
          f"iw={args.input_width or args.result_width} rw={args.result_width} "
          f"only={args.only} reduce_markers={args.reduce_markers} {result} ({seconds:.2f} s)")
