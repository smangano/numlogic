"""Table 1494, top model with k real cells under the top: how far does the ceiling on long-run growth come down?

    python3 -B claude/review/checks/merged-search/keepcap.py 0 3 4        about 40 s

The model is the one of structure-1494/arrival_word.py.  There only the top bit is known at the start of a pair of
blocks, and at every tick the scan enters under it in an arbitrary state: 34 blocks, 320 allowed pairs, fastest cycle
2/9.  Here k further cells of arbitrary content lie under the top bit at the start of each pair, and the arbitrary
state enters under those.  Every row wide enough has such cells, so the allowed pairs still contain every pair that a
real orbit can use, and the fastest cycle of the smaller graph is still a ceiling on the long-run growth.

Control: the pairs used by 60 random orbits of 1500-bit rows must all be allowed.
"""
import itertools
import os
import random
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "structure-1494"))
import arrival_word as aw      # noqa: E402
from scan import F             # noqa: E402


def real_pairs():
    seen, rng = set(), random.Random(3)
    for _ in range(60):
        x, moves = rng.getrandbits(1500) | 1 << 1499, ""
        for _ in range(1000):
            y = F(x)
            moves, x = moves + ("G" if y.bit_length() > x.bit_length() else "S"), y
        row = []
        for g in [len(g) + 1 for g in moves.split("S")[1:-1]]:
            if g < 4:
                row.append((g, 0))
            elif row:
                row[-1] = (row[-1][0], row[-1][1] + 1)
        seen |= set(zip(row, row[1:]))
    return seen


if __name__ == "__main__":
    seen = real_pairs()
    for k in [int(a) for a in sys.argv[1:]]:
        t0 = time.time()
        start = {low + (1,) for low in itertools.product((0, 1), repeat=k)}
        chains = [((b,), now) for b, now in aw.blocks(start)]
        nb = len(chains)
        chains = [(c + (b,), now) for c, old in chains for b, now in aw.blocks(old)]
        allowed = {c for c, _ in chains}
        speed, cycle = aw.fastest(list(allowed))
        assert seen <= allowed, sorted(seen - allowed)
        print(f"k={k}: {nb} blocks, {len(allowed)} pairs, fastest cycle {speed} = {float(speed):.5f}, blocks (a, r) {cycle}; "
              f"the {len(seen)} pairs of 60 random orbits are all allowed; {time.time() - t0:.0f} s", flush=True)
