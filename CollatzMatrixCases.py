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


def upstream_replay(checkout, semiring, dimension, width, only, timeout):
    """Run Z3 on the original order-encoded SAT instance as a solver-only check."""
    revision = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != UPSTREAM_COMMIT:
        raise ValueError(f"expected upstream commit {UPSTREAM_COMMIT}, got {revision}")
    with tempfile.TemporaryDirectory(prefix="collatz-matrix-") as directory:
        root = Path(directory)
        rules = root / "aligned.srs"
        rules.write_text("".join(
            f"{lhs} {'->|' if strict else '->='} {rhs}\n"
            for lhs, rhs, strict in aligned_rules(only)
        ))
        generated = subprocess.run(
            [sys.executable, str(checkout.resolve() / "prover/main.py"), str(rules),
             "-i", semiring, "-d", str(dimension), "-rw", str(width), "-any", "-work", "1", "-p"],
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
    parser.add_argument("--only", choices=["zero", "one", "both"], default="both")
    parser.add_argument("--timeout-ms", type=int, default=60000)
    args = parser.parse_args()
    if args.dimension < 1 or args.result_width < 2 or args.timeout_ms < 1:
        parser.error("dimension and timeout must be positive and result width must be at least two")
    result, seconds = upstream_replay(args.upstream, args.semiring, args.dimension,
                                      args.result_width, args.only, args.timeout_ms)
    print(f"upstream-cnf {args.semiring} d={args.dimension} rw={args.result_width} "
          f"only={args.only} {result} ({seconds:.2f} s)")
