"""Bound the number of messages by SAT. Solver output is checked separately.

Each low word L chooses color i. A[i,H] permits high H with color i.
E[i,q,e,j] says a low of color i leaves state q at the cut and can
become color j if the scan of H emits e at its first bit.
This splits the transition implication into low and high clauses.
"""

import argparse
import json
from pathlib import Path
import conflicts
import subprocess
import tempfile
from machine import Cut, scan, normalize

DATA = Path(__file__).resolve().parents[2] / "results/rigidity1494"


def high_graph(depth):
    """Superset of high words in any shortest abstract path, for any coloring."""
    states = [0]
    seen = {0}
    for h in states:
        for q in range(3):
            j = scan(q, h) >> 1
            if j.bit_length() <= depth and j not in seen:
                states.append(j)
                seen.add(j)
    return states


class Formula:
    def __init__(self):
        self.num = 0
        self.clauses = []

    def block(self, count):
        self.num += count
        return range(self.num - count + 1, self.num + 1)

    def solve(self, secs, solver="cadical"):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "problem.cnf"
            with path.open("w") as file:
                file.write(f"p cnf {self.num} {len(self.clauses)}\n")
                file.writelines(self.clauses)
            args = (
                [solver, "-q", "-t", str(secs)] if solver == "cadical" else [solver, "-dimacs"]
            )
            try:
                run = subprocess.run(
                    args + [str(path)], capture_output=True, timeout=secs + 2, text=True
                )
            except subprocess.TimeoutExpired:
                return "limit", None
            if run.returncode not in (0, 10, 20):
                raise RuntimeError(run.stderr[:800] + run.stdout[:800])
            if "s UNSATISFIABLE" in run.stdout:
                return "unsat", None
            if "s SATISFIABLE" in run.stdout:
                positive = {
                    int(x)
                    for line in run.stdout.splitlines()
                    if line.startswith("v ")
                    for x in line.split()[1:]
                    if int(x) > 0
                }
                return "sat", positive
            return "limit", None


def encode(a, ceil, k, clique, strengthen=False):
    """Pin a checked clique by renaming the messages. Stronger clauses are redundant."""
    if k < len(clique) or k < 1:
        raise ValueError("Use at least as many colors as the checked clique.")
    highs = high_graph(ceil - a.n)
    cnf = Formula()
    add = cnf.clauses.append
    colors = range(k)
    accept = {h: cnf.block(k) for h in highs}
    edge = {(q, e): [cnf.block(k) for i in colors] for q in range(3) for e in range(2)}
    label = {l: cnf.block(k) for l in range(a.size)}
    for i in colors:
        add(f"{accept[0][i]} 0\n")
    for i, l in enumerate(clique):
        add(f"{label[l][i]} 0\n")
    if strengthen:
        # A color present on a reached low at H must admit H. A color
        # present on a low that later exits from H must forbid H.
        bad = {}
        for h in highs:
            for l, x in label.items():
                if conflicts.escapes(l + (h << a.n), ceil, bad):
                    for i, v in enumerate(x):
                        add(f"-{v} -{accept[h][i]} 0\n")
        for i, l in enumerate(clique):
            for j, v in enumerate(label[l]):
                if j != i:
                    add(f"-{v} 0\n")
    for h in highs:
        for q in range(3):
            nh, e = divmod(scan(q, h), 2)
            for i in colors:
                for j, v in enumerate(edge[q, e][i]):
                    dst = "" if nh not in accept else f"{accept[nh][j]} "
                    add(f"-{accept[h][i]} -{v} {dst}0\n")
    for l, x in label.items():
        # At least one. If several are true, selecting any one preserves closure.
        add(" ".join(map(str, x)) + " 0\n")
        _, q, _, y = a.low[l]
        for e in (0, 1):
            target = y + e * (a.size // 2)
            rows = edge[q, e]
            nxt = label[target]
            for i, v in enumerate(x):
                for j, w in enumerate(nxt):
                    add(f"-{v} -{w} {rows[i][j]} 0\n")
        # Redundant, but addition of known reachable rows helps propagation.
        for h in sorted(a.profiles[l] - {0}):
            for i, v in enumerate(x):
                add(f"-{v} {accept[h][i]} 0\n")
    return cnf, label


def solve(a, ceil, k, clique, secs, solver="cadical", strengthen=False):
    cnf, label = encode(a, ceil, k, clique, strengthen)
    status, model = cnf.solve(secs, solver)
    stat = dict(status=status, variables=cnf.num, clauses=len(cnf.clauses))
    if model is not None:
        msg = normalize(next(i for i, v in enumerate(x) if v in model) for x in label.values())
        res = a.close(msg, ceil)
        assert res["safe"] and res["messages"] <= k
        stat["check"] = res
        return stat, msg
    return stat, None


def adjacent(a, b, cap, next_cap, k, clique, seconds, solver):
    """Can k messages at n be extended with any number of messages at n+1?

    The finest possible child sends (parent color, extra bit). If any
    deterministic update works, this one works by refinement.
    """
    assert b.n == a.n + 1
    f, x = encode(a, cap, k, clique)
    g, y = encode(b, next_cap, 2 * k, [])
    offset = f.num
    f.num += g.num
    for line in g.clauses:
        f.clauses.append(
            " ".join(
                str(j + offset if j > 0 else j - offset if j < 0 else 0)
                for j in map(int, line.split())
            )
            + "\n"
        )
    for low, child in y.items():
        bit = low // a.size
        for j, w in enumerate(child):
            v = offset + w
            if j // k != bit:
                f.clauses.append(f"-{v} 0\n")
            else:
                t = x[low % a.size][j % k]
                f.clauses.extend([f"-{t} {v} 0\n", f"{t} -{v} 0\n"])
    status, model = f.solve(seconds, solver)
    if model is None:
        return status, None
    msg = normalize(next(i for i, v in enumerate(ls) if v in model) for ls in x.values())
    assert a.close(msg, cap)["safe"]
    assert b.close(normalize(msg + tuple(i + k for i in msg)), next_cap)["safe"]
    return status, msg


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=range(1, 15))
    parser.add_argument("kind", choices=("tight", "uniform"))
    parser.add_argument("k", type=int)
    parser.add_argument("--seconds", type=int, default=60)
    parser.add_argument("--solver", choices=("cadical", "z3"), default="cadical")
    parser.add_argument("--strong", action="store_true")
    parser.add_argument("--adjacent", action="store_true")
    args = parser.parse_args()
    a = Cut(args.n)
    record, _ = conflicts.cell(a.n, args.kind)
    if args.adjacent:
        if a.n >= 14:
            parser.error("Adjacent mode needs n < 14")
        from widening import direct, lift, maximum

        b = Cut(a.n + 1)
        cap = record["ceiling"]
        next_cap = b.peak if args.kind == "tight" else 2 * b.n + 1
        group = maximum(lift(direct(a.n, cap), direct(b.n, next_cap)))
        status, msg = adjacent(a, b, cap, next_cap, args.k, group, args.seconds, args.solver)
        print(status)
    else:
        stat, msg = solve(
            a,
            record["ceiling"],
            args.k,
            record["clique_lows"],
            args.seconds,
            args.solver,
            args.strong,
        )
        print(stat)
    if msg is not None:
        print(json.dumps(msg))


if __name__ == "__main__":
    main()
