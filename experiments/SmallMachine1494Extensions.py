"""Check padded widths 1 through 32 for table 1494, including zero.

Run python3 -B experiments/SmallMachine1494Extensions.py from the repo root.
E_j counts distinct full-integer response vectors through j extra bits.
Equal columns give identical responses by SmallMachineGrowth.start_eq.
The converse and the CB/AC pattern here are finite checks only.
"""
from itertools import combinations
from pathlib import Path
import sys

from SmallMachineArithmetic import dec, require

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude/review/checks/merged-search"))
from merged import NEXT, OUT, step, tick

BASELINES = {
    12: [78, 131, 137, 137],
    16: [336, 582, 598, 599],
    21: [1756, 3498, 3588, 3589],
    32: [67117, 177220, 180502, 180503],
}


def run(x, ticks):
    for _ in range(ticks):
        x = tick(x)
    return x


def check(n, seeds):
    ties = [list(seeds)]
    counts = []
    for j in range(4):
        remaining = []
        for words in ties:
            groups = {}
            for w in words:
                # Adding a high zero only ticks an already matched output.
                # At depth zero test t=0, then only t with top bit one.
                values = tuple(run(seeds[w] + (t << n), n + j)
                               for t in range((1 << j) // 2, 1 << j))
                groups.setdefault(values, []).append(w)
            remaining.extend(g for g in groups.values() if len(g) > 1)
        ties = remaining
        counts.append(len(seeds) - sum(len(g) - 1 for g in ties))
        if j == 2:
            for g in ties:
                for u, v in combinations(g, 2):
                    # Exclude the common final start state used by merged.py.
                    i = next(i for i in range(n) if u[i] != v[i])
                    require(i + 1 < n and {u[i:i+2], v[i:i+2]} == {bytes([2, 1]), bytes([0, 2])},
                            ("expected CB/AC", n, seeds[u], seeds[v], i))
    print(n, len(seeds), *counts, flush=True)
    require(not ties, ("unseparated columns", n, [seeds[w] for w in ties[0]] if ties else []))
    if n in BASELINES:
        require(counts == BASELINES[n], (n, counts))
    return counts[2] < len(seeds)


def main():
    table = dec(1494, 3)
    for (q, b), row in table.items():
        require((NEXT[q][b], OUT[q][b]) == row, ("table mismatch", q, b))
    print("width columns E_0 E_1 E_2 E_3")
    seeds = {bytes([0]): 0}
    first = None
    for n in range(1, 33):
        # Each additional bit extends the column deterministically.
        # Keep one actual input per column, including zero extensions.
        seeds = {step(w, b): x + (b << (n - 1))
                 for b in (0, 1) for w, x in seeds.items()}
        if check(n, seeds) and first is None:
            first = n
    require(first == 16, ("first width needing three bits", first))
    print("Through width 32, all two-bit ties between distinct columns first differ as CB/AC.")


if __name__ == "__main__":
    main()
