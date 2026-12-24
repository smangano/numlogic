"""Replay the 17-state lower bounds using only the CSV and the scanner tables."""
import argparse
import csv
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "claude" / "machines"))
from show import dec, step

SLACK = {13815: 3, 40374: 4}
CSV = ROOT / "results" / "countdown-prefixes.csv"


def require(test, message):
    if not test:
        raise ValueError(message)


def scanner(code, record):
    # Check the bit-by-bit scanner against the independently stored arithmetic
    # recurrence on every value whose successor is used in this certificate.
    table = dec(code, 3)

    @lru_cache(None)
    def arithmetic(x):
        if x < 2:
            return record["base"][x]
        for m, r, a, b, p, d in record["rules"]:
            if x % m == r:
                return p * arithmetic(a * (x // m) + b) + d
        raise ValueError(f"No recurrence for {code}, {x}")

    @lru_cache(None)
    def tick(x):
        y = step(table, 3, x)
        require(y == arithmetic(x), f"Scanner mismatch at {code}, {x}")
        return y
    return tick


def check(code, rows, record):
    tick = scanner(code, record)
    edges, vertices = set(), set()
    for line, row in rows:
        u, v, suffix = (row[k] for k in ("positive", "negative", "suffix"))
        where = f"{code} line {line}"
        require(u != v and u.startswith("#") and v.startswith("#"), where)
        require(row["yes_i"] == row["no_i"] == "0", f"{where}: nonterminal")
        # Both completed words must be canonical, including the empty bits of zero.
        for p, key in ((u, "yes_y"), (v, "no_y")):
            y = int(row[key])
            require(y >= 0 and p + suffix == "#" + (bin(y)[2:][::-1] if y else ""),
                    f"{where}: invalid word for {key}")
        x = int(row["seed"])
        require(x > 0, f"{where}: expected a positive seed")
        for _ in range(x.bit_length()):
            x = tick(x)
        require(x == int(row["yes_y"]), f"{where}: false positive witness")

        y = int(row["no_y"])
        mu, d = int(row["entry"]), int(row["period"])
        require(mu > SLACK[code] and d > 0, f"{where}: entry or period")
        path = []
        for _ in range(mu + d):
            require(y not in path, f"{where}: earlier repeat")
            path.append(y)
            y = tick(y)
        require(y == path[mu], f"{where}: claimed repeat absent")
        edge = tuple(sorted((u, v)))
        require(edge not in edges, f"{where}: duplicate pair")
        edges.add(edge)
        vertices.update(edge)
    require(len(vertices) == 17, f"{code}: expected 17 prefixes")
    require(edges == set(combinations(sorted(vertices), 2)), f"{code}: missing pair")
    print(code, "verified", len(vertices), "prefixes and", len(edges), "terminal pairs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", nargs="?", type=Path, default=CSV)
    args = parser.parse_args()
    rows = {code: [] for code in SLACK}
    with args.csv.open(newline="") as f:
        for n, row in enumerate(csv.DictReader(f), 2):
            rows[int(row["code"])].append((n, row))
    catalogue = json.loads((ROOT / "results" / "small-machine-arithmetic.json").read_text())
    records = {m["code"]: m for m in catalogue["machines"]}
    for code in SLACK:
        check(code, rows[code], records[code])


if __name__ == "__main__":
    main()
