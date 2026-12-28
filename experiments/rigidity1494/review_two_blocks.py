"""Replay Claude's depth-15 two-block count and compare the paired test.

Use the packed Lean filter directly, without generating the smaller filters.
Survival means only that this particular filter finds no rejection.
"""

from itertools import product

from blind15 import DEAD, FIFTEEN, filter_table


def accepts_tree(table, blocks):
    """Close under both choices at block boundaries, starting at state 0."""
    seen = {0}
    queue = [0]
    for start in queue:
        for block in blocks:
            q = start
            for label in block:
                q = table[q][int(label)]
                if q == DEAD:
                    return False
            if q not in seen:
                seen.add(q)
                queue.append(q)
    return True


def main():
    table = filter_table(FIFTEEN)
    words = ["".join(w) for n in range(1, 5) for w in product("0123", repeat=n)]
    pairs = [(u, v) for u in words for v in words if u[0] < v[0]]
    direct = {(u, v) for u, v in pairs if accepts_tree(table, (u, v))}
    paired = {(u, v) for u, v in pairs if accepts_tree(table, (u + v, v + u))}
    zeros = {(u, v) for u, v in direct if set(u) == {"0"}}
    print(f"Pairs: {len(pairs)}, direct: {len(direct)}, paired: {len(paired)}")
    print(f"Direct survivors with an all-zero block: {len(zeros)}")
    print("Direct survivors of maximum length at most three:",
          sorted((u, v) for u, v in direct if max(len(u), len(v)) <= 3))
    if not direct <= paired or ("0", "2120") not in paired - direct:
        raise AssertionError("unexpected relation between the two tests")
    if (len(pairs), len(direct), len(paired), len(zeros)) != (43350, 57, 124, 18):
        raise AssertionError("unexpected depth-15 counts")


if __name__ == "__main__":
    main()
