"""Replay 25902 and the 343 development controls. No search or holdout access.

Run python3 -B experiments/SmallMachinePriceState.py from the repo root.
The first three CSV columns are the projection of bfc96b1:results/orbit-feature-input.csv.
For an exclusion, the last column lists positive inputs whose inequalities add
to a contradiction. Empty entries have a separate one-tick proof below.
"""
import csv
import hashlib
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude/machines"))
from show import dec, step

PROJECTION = "72ebe7faf05c0658cce2bfd02ed58cffac8a3abdc306f32456b3b48bf0a4637f"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def end(table, x, state=0):
    while x:
        state = table[state, x % 2][0]
        x //= 2
    return state


def price(x, zero):
    return x.bit_length() + (zero - 1) * (x.bit_length() - x.bit_count())


def check_exclusion(code, table, inputs):
    """No bound on either positive price or on the three real state charges."""
    require(1 <= len(inputs) <= 4 and min(inputs) > 0, code)
    outputs = [step(table, 3, x) for x in inputs]
    require(Counter(end(table, x) for x in inputs) ==
            Counter(end(table, y) for y in outputs), (code, "state charges"))
    delta = [sum(format(y, "b").count(b) for y in outputs if y) -
             sum(format(x, "b").count(b) for x in inputs) for b in "01"]
    require(min(delta) >= 0 and max(delta) > 0, (code, delta))


def check_control(code, table):
    """Check either unit prices and a state charge, or prices (2,1) alone."""
    if code in (25785, 41337):
        zero, charged = 2, None
    elif code in (2049, 9819, 9825):
        zero, charged = 1, 2
    elif code in (44265, 44475, 44481):
        zero, charged = 1, 0
    else:
        raise ValueError(code)

    def budget(q):
        # Lower bound on price read minus retained output price so far.
        return 2 if zero == 2 and q != 0 else 1

    def score(x, start=0):
        return price(x, zero) + (end(table, x, start) == charged)

    require(score(step(table, 3, 0)) <= score(0), (code, "zero"))
    todo, seen = [], set()
    for b in range(2):
        q = table[0, b][0]  # first emission is discarded
        require(budget(q) <= (1 if b else zero), (code, "first"))
        todo.append((q, 0))
    while todo:
        q, v = todo.pop()  # states on input and retained output
        if (q, v) in seen:
            continue
        seen.add((q, v))
        u, lo = table[q, 0]
        flush = lo + 2 * table[u, 0][1]
        require(score(flush, v) <= budget(q) + (q == charged), (code, "stop"))
        # Trimming any high zero saves >= 1 and can add at most 1 in charge.
        for b in range(2):
            u, e = table[q, b]
            require(budget(u) <= budget(q) + (zero - 1) * (e - b), (code, "edge"))
            todo.append((u, table[v, e][0]))


def main():
    with Path(__file__).with_suffix(".csv").open(newline="") as file:
        rows = list(csv.DictReader(file))
    data = "code,C,P\n" + "".join(f"{r['code']},{r['C']},{r['P']}\n" for r in rows)
    require(hashlib.sha256(data.encode()).hexdigest() == PROJECTION, "development rows")
    counts = Counter()
    for row in rows:
        code = int(row["code"])
        table = dec(code, 3)
        for q in range(3):  # after two padding zeros every further emission is zero
            u = table[table[q, 0][0], 0][0]
            for _ in range(3):
                u, e = table[u, 0]
                require(e == 0, (code, "flush"))
        xs = list(map(int, row["inputs"].split()))
        if xs:
            check_exclusion(code, table, xs)
        else:
            require(row["C"] == "1" or row["P"] == "1", code)
            check_control(code, table)
        counts[len(xs)] += 1
    print("Exclusions by number of comparisons:", sorted((k, v) for k, v in counts.items() if k))
    print("Separate proofs:", counts[0], "  Both M10 searches missed:",
          sum(r["C"] == r["P"] == "0" for r in rows))

    # Worked example only. The all-input strict proof is in the accompanying note.
    table = dec(25902, 3)
    x = 16
    for _ in range(7):
        print(x, format(x, "b"), price(x, 4) + 2 * (end(table, x) == 1))
        x = step(table, 3, x)


if __name__ == "__main__":
    main()
