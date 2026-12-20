"""Derive and check scalar recurrences and exact one-tick images for 24 tables.

Run with --write to regenerate the JSON, or without arguments to verify it.
See notes/small-machine-arithmetic.md for the proof and the data format.
"""
import argparse
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
CATALOGUE = ROOT / "results" / "small-machine-arithmetic.json"
sys.path.insert(0, str(ROOT / "claude" / "machines"))
from audit_families import canonical, require
from show import dec, step

# SmallMachineFamilies.targets, sorted by table code.
CODES = (315, 321, 1494, 1611, 9450, 10134, 11286, 13814, 13815, 13820,
         14031, 14247, 14252, 17169, 17262, 20358, 23643, 23649, 25902,
         28350, 28724, 40338, 40374, 40554)
STATES = range(3)
BITS = range(2)


def zero_tail(table):
    """Full output at input zero, verified by the scan recurrence."""
    tail = [table[q, 0][1] + 2 * table[table[q, 0][0], 0][1] for q in STATES]
    for q in STATES:
        nxt, bit = table[q, 0]
        require(tail[q] == bit + 2 * tail[nxt], "Nonterminating zero tail")
    return tail


def prefix(table, k, r):
    """State and retained output after exactly k wires, low first."""
    q = c = 0
    for i in range(k):
        r, b = divmod(r, 2)
        q, bit = table[q, b]
        if i:
            c += 2**(i - 1) * bit
    return q, c


def scalar_rules(table):
    # Use the shortest nonempty prefix for each state. Break ties by
    # retained output and then by input, so the catalogue is reproducible.
    address = {}
    for d in (1, 2):
        for b in range(2**d):
            q, c = prefix(table, d, b)
            candidate = (d, c, b)
            if q not in address or candidate < address[q]:
                address[q] = candidate
    require(len(address) == 3, "Need longer state addresses")
    rules = []
    for k in (2, 3):
        for r in range(2**k):
            if k == 3 and any(r % m == s for m, s, *_ in rules):
                continue
            q, c = prefix(table, k, r)
            d, low, b = address[q]
            if d < k:
                p = 2**(k - d)
                rules.append([2**k, r, 2**d, b, p, c - p * low])
    return rules


def minimize(rows):
    """Merge equivalent states. The reachable input rows are in BFS order."""
    labels = [accept for accept, _, _ in rows]
    while True:
        signatures = [(ok, labels[i], labels[j]) for ok, i, j in rows]
        distinct = list(dict.fromkeys(signatures))
        refined = [distinct.index(s) for s in signatures]
        if labels == refined:
            return [list(s) for s in distinct]
        labels = refined


def image_rules(table, tail):
    def pull(states, out):
        return frozenset(q for (q, _), (nxt, bit) in table.items()
                         if bit == out and nxt in states)

    # Some states can emit all zeros via a nonzero input prefix.
    zero = frozenset(q for q in STATES if tail[q] == 0)
    while (extra := pull(zero, 0) - zero):
        zero |= extra
    require(pull(zero, 0) == zero, "Leading zero changed the image test")
    first = {table[0, b][0] for b in BITS}
    subsets = [zero]
    rows = []
    for states in subsets:
        row = [int(bool(states & first))]
        for b in BITS:
            target = pull(states, b)
            if target not in subsets:
                subsets.append(target)
            row.append(subsets.index(target))
        rows.append(row)
    return minimize(rows)


def accepts(rows, y):
    q = 0
    for b in format(y, "b"):
        q = rows[q][1 + int(b)]
    return bool(rows[q][0])


def image_gcd(rows, small):
    # Finite witnesses bound the gcd from above. A product with the
    # remainder mod g checks the matching lower bound for every output.
    g = math.gcd(*small)
    require(g > 0, "Need a positive witness")
    todo = [(0, 0)]
    for q, r in todo:
        require(not rows[q][0] or r == 0, "Need more gcd witnesses")
        for b in BITS:
            pair = (rows[q][1 + b], (2*r + b) % g)
            if pair not in todo:
                todo.append(pair)
    return g


def record(code):
    table = dec(code, 3)
    tail = zero_tail(table)
    base = [tail[table[0, b][0]] for b in BITS]
    rules = scalar_rules(table)
    image = image_rules(table, tail)
    for r in range(8):
        require(sum(r % m == s for m, s, *_ in rules) == 1, f"{code}: partition")
    for m, r, a, b, p, d in rules:
        n = int(r < 2)  # least admissible parameter
        require(a < m and a*n + b < m*n + r and d >= 0, f"{code}: descent")
        q, c = prefix(table, m.bit_length() - 1, r)
        state, low = prefix(table, a.bit_length() - 1, b)
        require(q == state and p*a == m and p*low + d == c, f"{code}: identity")

    values = base.copy()
    for x in range(4096):
        if x >= 2:
            (m, _, a, b, p, d), = (row for row in rules if x % row[0] == row[1])
            values.append(p * values[a * (x // m) + b] + d)
        require(values[x] == step(table, 3, x), f"{code}: tick at {x}")
        require(accepts(image, values[x]), f"{code}: missing output at {x}")
    small = {y for y in range(256) if accepts(image, y)}
    # At most one dropped wire + eight output bits + two edges to a quiet state.
    require(small == {y for y in values[:2048] if y < 256}, f"{code}: range")
    missing = next((y for y in range(256) if y not in small), None)
    require((missing is None) == all(row[0] for row in image), f"{code}: onto")
    return dict(code=code, family=canonical(table), base=base, rules=rules, image=image,
                first_missing=missing, gcd=image_gcd(image, small))


def formula(rules, r):
    """Combine the two parities of n into the printed entry for F(4n+r)."""
    by_input = {(m, s): (a, b, p, d) for m, s, a, b, p, d in rules}
    if (4, r) in by_input:
        a, b, p, d = by_input[4, r]
        require((a, p) == (2, 2), "Unexpected two-bit rule")
        return "AB"[b] + (f"+{d}" if d else "")
    a, b, p, d = by_input[8, r]
    u, v, w, e = by_input[8, r + 4]
    if u == 4:
        require((r, a, b, p, d, v, w) == (1, 2, 0, 4, 4-e, 1, 2), "Unexpected K")
        return f"K_{e}"
    require((a, p, u, w) == (2, 4, 2, 4), "Unexpected three-bit rule")
    # The argument is n - parity(n) + (b if n is even else v).
    term = ("4F(n-p)", "D", "4F(n+1-2p)", "4F(n+1-p)")[2*b + v]
    return term + (f"+{d}" if d else "") + (f"{e-d:+d}p" if e != d else "")


def check_tables(machines):
    """Guard the typeset equations and range tests against transcription errors."""
    lines = (ROOT / "notes" / "small-machine-arithmetic.md").read_text(encoding="utf-8").splitlines()
    groups = {}
    for machine in machines:
        code, family = machine["code"], machine["family"]
        a, b = machine["base"]
        cells = [str(code), f"`{family}`", f"$({a},{b})$"]
        cells.extend(f"${formula(machine['rules'], r)}$" for r in range(4))
        require("| " + " | ".join(cells) + " |" in lines, f"{code}: printed formula")
        rows = tuple(map(tuple, machine["image"]))
        groups.setdefault((rows, machine["first_missing"]), []).append(str(code))
    for (rows, missing), codes in groups.items():
        cells = [", ".join(codes), "none" if missing is None else str(missing)]
        for i in (1, 2, 0):
            cells.append("`" + "".join(str(row[i]) for row in rows) + "`")
        require("| " + " | ".join(cells) + " |" in lines, f"{codes}: printed image")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the JSON catalogue")
    args = parser.parse_args()
    machines = [record(c) for c in CODES]
    require(len(set(CODES)) == 24, "Roster changed")
    samples = [tuple(step(dec(c, 3), 3, x) for x in range(8)) for c in CODES]
    require(len(set(samples)) == 24 and len({s[:7] for s in samples}) == 23,
            "Unexpected distinguishing inputs")
    images = {json.dumps(m["image"]) for m in machines}
    masks = {tuple(accepts(m["image"], y) for y in range(64)) for m in machines}
    require(len(masks) == len(images) == 19, "Image classes differ")
    # Keep one compact record per line for small, reviewable diffs.
    body = ",\n".join("    " + json.dumps(m) for m in machines)
    data = '{\n  "machines": [\n' + body + '\n  ]\n}\n'
    if args.write:
        CATALOGUE.write_text(data, encoding="utf-8")
    require(CATALOGUE.read_text(encoding="utf-8") == data, "Catalogue needs --write")
    check_tables(machines)
    print("24 tables, 4096 ticks and 256 output queries each. 19 distinct images.")
    print("Onto:", [m["code"] for m in machines if m["first_missing"] is None])
    print("Nonunit gcd:", [(m["code"], m["gcd"]) for m in machines if m["gcd"] > 1])


if __name__ == "__main__":
    main()
