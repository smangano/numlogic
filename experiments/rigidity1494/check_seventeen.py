"""Independently color the depth-16 words for Claude's 17-state bound.

Requires Python 3.10+ and Z3 on PATH. Run without -O. Pass --words the
headerless word/edge-count/clique-size TSV from replay17.py to check the
arithmetic search too. Without it, recheck only the words in the saved
table. No solver time limit or original solver log is used.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import combinations
from pathlib import Path

from blind15 import DEAD, SIXTEEN, filter_table
from check_eleven import find_clique
from check_next import z3_check
from symbolic_cuts import raw_filter

SAVED = Path(__file__).resolve().parents[2] / "results/rigidity1494/depth16-M16.tsv"
COLORS = 15
HEADER = ("word\tedges2\tclique2\tplain2\tdeterministic2"
          "\tedges6\tclique6_capped\tplain6\tdeterministic6")


def edge_sets(word):
    """Apply the depth-16 Lean filter to x y^k z. Include both endpoint cuts.

    For cuts i < j, x = w[:i], y = w[i:j], z = w[j:]. Start with k = 0
    (deletion), skip k = 1 (the accepted word), and test k = 2 through 6
    until the first rejection. Record the ordinary graph separately.
    """
    table = filter_table(SIXTEEN)
    labels = bytes(map(int, word))

    def run(q, block):
        for a in block:
            q = table[q][a]
            if q == DEAD:
                break
        return q

    states = [0]
    for a in labels:
        states.append(table[states[-1]][a])
    assert states[-1] != DEAD and table[DEAD] == [DEAD]*4
    ordinary, extra = set(), set()
    for j in range(1, len(states)):
        right = labels[j:]
        for i in range(j):
            if run(states[i], right) == DEAD:
                ordinary.add((i, j))
                continue
            q = states[j]
            loop = labels[i:j]
            for power in range(2, 7):
                q = run(q, loop)
                if run(q, right) == DEAD:
                    (ordinary if power == 2 else extra).add((i, j))
                    break
    return ordinary, ordinary | extra


def verdict(word, edges):
    # Encode an arbitrary graph in find_clique's intersection convention.
    # The singleton {i} meets j's mask exactly when the cuts can coexist.
    n = len(word) + 1
    singletons = [1 << i for i in range(n)]
    masks = [(1 << n) - 1 for _ in range(n)]
    for i, j in edges:
        masks[i] ^= singletons[j]
        masks[j] ^= singletons[i]
    for size in range(COLORS + 1, 0, -1):
        clique = find_clique(singletons, masks, size)
        if clique:
            break
    assert clique and len(set(clique)) == size
    assert all(ij in edges for ij in combinations(sorted(clique), 2))
    if size > COLORS:
        return len(edges), size, 0, 0
    # Test direct implications on four-bit colors. Relabeling the found
    # clique to 0,1,... preserves both plain and deterministic colorings.
    plain, det = z3_check(word, COLORS, edges, clique)
    assert plain or not det
    return len(edges), size, int(plain), int(det)


def check_word(word):
    ordinary, power = edge_sets(word)
    return verdict(word, ordinary) + verdict(word, power)


def check(rows):
    assert len(rows) == 1925
    assert all(q <= COLORS and e <= f and q <= r <= COLORS+1
               for e, q, _, _, f, r, _, _ in rows.values())
    assert Counter((v[2], v[3]) for v in rows.values()) == {
        (0, 0): 1269, (1, 0): 654, (1, 1): 2}
    assert Counter((v[5] > COLORS, v[6], v[7]) for v in rows.values()) == {
        (True, 0, 0): 1584, (False, 0, 0): 260, (False, 1, 0): 81}
    long = "12212332321020230302120023300210002233323230021221022303030002102120232330000200210023"
    assert {w for w, v in rows.items() if v[3]} == {long, long[3:]}
    # A Z3 witness on the longer word also works on the shorter one
    # after dropping the first three colors. Check both without a solver.
    witness = "254254079cb68deb0dcd254e139cdeb687542a079cb0deb6541542ab0dcde134eb658dcb0758754e134e139"
    run = raw_filter(16)
    for offset in (0, 3):
        w, colors = long[offset:], witness[offset:]
        assert rows[w][1] == 10 and rows[w][5:] == (12, 1, 0)
        assert len(colors) == len(w)+1 and len(set(colors)) == COLORS
        ordinary, power = edge_sets(w)
        assert all(colors[i] != colors[j] for i, j in ordinary)
        assert all(colors[i+1] == colors[j+1] for i, j in combinations(range(len(w)), 2)
                   if colors[i] == colors[j] and w[i] == w[j])
        # Recheck every same-color splice directly on the 65,536 low rows.
        forward, backward = run(w), run(w, True)
        assert all(forward[i] & backward[j]
                   for i, a in enumerate(colors) for j, b in enumerate(colors) if a == b)
        # An explicit obstruction to this particular coloring. Arithmetic
        # replay counts distinct low endings, independent of the Lean table.
        i, j = 57-offset, 59-offset
        assert colors[i] == colors[j] and w[i:j] == "30" and (i, j) in power
        assert [run(w[:i] + "30"*k + w[j:])[-1].bit_count()
                for k in range(4)] == [27, 27, 27, 0]
    for k, start in ((2, 0), (6, 4)):
        print(f"Powers to {k}: {sum(v[start+1] > COLORS for v in rows.values())} by clique, "
              f"{sum(v[start+2] for v in rows.values())} plain, "
              f"{sum(v[start+3] for v in rows.values())} deterministic.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--words", type=Path, help="headerless arithmetic search TSV")
    parser.add_argument("--write", action="store_true", help="regenerate from --words")
    parser.add_argument("--jobs", type=int, default=6, help="concurrent workers")
    args = parser.parse_args()
    if args.write and not args.words:
        parser.error("--write needs --words")
    if args.words:
        lines = args.words.read_text().splitlines()
    else:
        lines = SAVED.read_text().splitlines()[1:]
    expected = {}
    for line in lines:
        word, edges, size, *_ = line.split("\t")
        assert word and set(word) <= set("0123") and word not in expected
        expected[word] = int(edges), int(size)
    assert len(expected) == 1925
    rows = {}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        pending = {pool.submit(check_word, w): w for w in expected}
        for task in as_completed(pending):
            w = pending[task]
            rows[w] = task.result()
            assert rows[w][:2] == expected[w], w
            if len(rows) % 100 == 0:
                print(f"Checked {len(rows)} / {len(expected)} words.", flush=True)
    check(rows)
    text = HEADER + "\n" + "".join(
        w + "\t" + "\t".join(map(str, v)) + "\n" for w, v in sorted(rows.items()))
    if args.write:
        SAVED.write_text(text)
    else:
        assert text == SAVED.read_text(), "Depth-16 M=16 results changed"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enforce all checks.")
    main()
