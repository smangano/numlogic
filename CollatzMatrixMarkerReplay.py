"""Split the published order-CNF by exhaustive cases on the outer marker."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace

from CollatzMatrixCases import UPSTREAM_COMMIT, aligned_rules


def original_encoder(checkout, dimension, width, only, semiring):
    """Retain the original encoder's CNF clauses and its order-variable IDs."""
    revision = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != UPSTREAM_COMMIT:
        raise ValueError(f"expected {UPSTREAM_COMMIT}, got {revision}")
    sys.path.insert(0, str(checkout.resolve() / "prover"))
    from main import encode
    from rules import parserules

    with tempfile.TemporaryDirectory() as directory:
        srs = Path(directory) / "aligned.srs"
        srs.write_text("".join(f"{left} {'->|' if eligible else '->='} {right}\n"
                               for left, right, eligible in aligned_rules(only)))
        args = SimpleNamespace(interpretation=semiring, dimension=dimension,
                               resultwidth=width-1, inputwidth=None, negwidth=0,
                               removeany=True,
                               marktop=None if semiring == "natural" else ["d"],
                               markbot=None if semiring == "natural" else ["c"])
        system = parserules(str(srs), False)
        encoder = encode(system, args)
    selectors = [encoder.variables[(">", rule.left, rule.right)]
                 for rule in system.rules if rule.strict]
    return encoder, selectors


def natural_cases(encoder, dimension, width):
    # After reversal c is innermost on both sides of the normalization rules.
    # Setting M_c to zero preserves those offset comparisons. Marker d is
    # outermost in the strict candidates; only its first row must witness
    # strictness, and its offset cancels. All resulting prefixes stay capped.
    def zeros():
        for i in range(dimension):
            for j in range(dimension):
                yield -encoder.variables[("M", ("c",), i, j, 0)]
                if i:
                    yield -encoder.variables[("M", ("d",), i, j, 0)]
            yield -encoder.variables[("v", ("d",), i, 0)]

    common = list(encoder.clauses) + [(v,) for v in zeros()]

    def entry_units(key, value):
        # Threshold k means that the encoded entry is at least k+1.
        if value:
            yield encoder.variables[key + (value-1,)]
        if value < width-1:
            yield -encoder.variables[key + (value,)]

    def extra(row, selector):
        clauses = [(unit,) for j, value in enumerate(row)
                   for unit in entry_units(("M", ("d",), 0, j), value)]
        if selector is not None:
            clauses.append((selector,))
        return clauses

    rows = [r for r in itertools.combinations_with_replacement(range(width), dimension)
            if math.gcd(*r) == 1]
    return common, rows, extra


def minmax_cases(encoder, dimension, width, semiring):
    # c is a constant and only row zero of d matters (-mbot c, -mtop d).
    # Subtract the smallest finite weight from all finite entries of the
    # outer row and its offset. Every finite output of either rule side
    # shifts by the same amount. Coordinate zero stays distinguished.
    entries = [("M", ("d",), 0, j) for j in range(dimension)] + [("v", ("d",), 0)]
    common = list(encoder.clauses)
    for j in range(1, dimension-1):
        for i in range(width-1):
            common.append((-encoder.variables[entries[j]+(i,)], encoder.variables[entries[j+1]+(i,)]))

    def zero_literals(position):
        key = entries[position]
        first = encoder.variables[key+(0,)]
        if semiring == "tropical":
            return [-first]  # ordinal 0 is finite zero
        if width == 2:
            return [first]  # the arctic domain then contains only -infinity and 0
        return [first, -encoder.variables[key+(1,)]]  # ordinal 1 is finite zero

    def extra(pivot, selector):
        # Exactly this position is the first finite weight attaining zero.
        clauses = [] if selector is None else [(selector,)]
        clauses.extend((lit,) for lit in zero_literals(pivot))
        for j in range(pivot):
            clauses.append(tuple(-lit for lit in zero_literals(j)))
        return clauses

    return common, list(range(dimension+1)), extra


def dimacs_body(clauses):
    return "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", required=True, type=Path)
    parser.add_argument("--dimension", type=int, default=3)
    parser.add_argument("--result-width", type=int, default=8)
    parser.add_argument("--only", choices=["zero", "one", "both"], default="both")
    parser.add_argument("--semiring", choices=["natural", "tropical", "arctic"], default="natural")
    parser.add_argument("--timeout", type=float, default=90, help="seconds per solver query")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--row", type=str, action="append", help="one sorted row, e.g. 0,1,1")
    parser.add_argument("--split-strict", action="store_true",
                        help="check one subcase per eligible strict rule with all other rules weak")
    args = parser.parse_args()
    d, width = args.dimension, args.result_width
    if min(d, args.jobs) < 1 or width < 2 or args.timeout <= 0:
        parser.error("invalid dimension, width, jobs or timeout")
    encoder, selectors = original_encoder(args.upstream, d, width, args.only, args.semiring)
    if args.semiring == "natural":
        common, cases, extra = natural_cases(encoder, d, width)
    else:
        common, cases, extra = minmax_cases(encoder, d, width, args.semiring)
    if args.row:
        if args.semiring != "natural":
            parser.error("--row selects natural primitive rows")
        selected = [tuple(map(int, text.split(","))) for text in args.row]
        if not all(r in cases for r in selected) or len(set(selected)) != len(selected):
            parser.error("rows must be distinct sorted primitive rows within the coefficient cap")
        cases = selected
    nv, nc, base = len(encoder.variables), len(common), dimacs_body(common)
    names = ["zero", "one"] if args.only == "both" else [args.only]
    strict_cases = list(zip(names, selectors)) if args.split_strict else [("any", None)]
    def check(case):
        marker, (strict_rule, selector) = case
        suffix = extra(marker, selector)
        instance = f"p cnf {nv} {nc+len(suffix)}\n".encode() + base + dimacs_body(suffix)
        start = time.monotonic()
        try:
            proc = subprocess.run(["z3", "-in", "-dimacs"], input=instance,
                                  capture_output=True, check=True, timeout=args.timeout)
        except subprocess.TimeoutExpired:
            status = "timeout"
        else:
            statuses = {b"s UNSATISFIABLE": "unsat", b"s SATISFIABLE": "sat", b"s UNKNOWN": "unknown"}
            answers = [statuses[line] for line in proc.stdout.splitlines() if line in statuses]
            if len(answers) != 1:
                raise RuntimeError(f"unexpected Z3 answer: {proc.stdout[:120]!r}")
            status = answers[0]
        marker_field = {"row": marker} if args.semiring == "natural" else {"pivot": marker}
        print(json.dumps(dict(dimension=d, result_width=width, only=args.only, **marker_field,
                              semiring=args.semiring,
                              strict=strict_rule, result=status,
                              timeout=args.timeout, seconds=round(time.monotonic()-start, 3))),
              flush=True)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(check, itertools.product(cases, strict_cases)))


if __name__ == "__main__":
    main()
