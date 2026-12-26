"""Exact tests for suffix selection rules on the 1494 record tree.

Membership may be arbitrary below suffix length s. From s onward, it
must agree on all nodes with the same suffix and depth modulo m.
Run with python3 -B experiments/SmallMachine1494NodeFilters.py.
"""
from SmallMachine1494NodePump import exact_levels
from SmallMachine1494RecordTree import feed, normalized

DEPTH = 25
TRAP = 'AACBBBAAAACBACB'


def tree(levels):
    children = {}
    for n in range(1, DEPTH+1):
        for v in levels[n]:
            if normalized(v):
                children[v] = set()
                if n > 1:
                    parent = feed(v, 0)
                    assert parent[0] == 'A'
                    children[parent[1:]].add(v)
    return children


def exclude(levels, children, s, m):
    # Every suffix is reachable by feeding the outputs of earlier scanners.
    possible = {(u, i) for u in levels[s] for i in range(m)}

    def tag(w):
        return w[-s:], len(w) % m

    # Each node is an obligation for its tag. Keep the last level open,
    # since we have no information about its children.
    obligations = [(tag(w), {tag(v) for v in vs})
                   for w, vs in children.items() if s <= len(w) < DEPTH]
    start = len(possible)
    removed = []
    while possible:
        bad = {t for t, choices in obligations if t in possible and
               possible.isdisjoint(choices)}
        if not bad:
            raise ValueError(f'{len(possible)} tags survived')
        removed.append(len(bad))
        possible -= bad
    print(f'suffix {s}, modulus {m}, excluded all {start} tags in rounds {removed}')
    return start


def main():
    levels = exact_levels(DEPTH)
    children = tree(levels)
    print('reachable at depth 25:', len(levels[DEPTH]), 'total nodes:', len(children))
    assert len(children) == 2115
    assert children[TRAP] == {'AAABAAABAAABACBA'}
    assert all(not children[v] for v in children[TRAP])
    for n in range(3, DEPTH, 3):
        nodes = [w for w in children if len(w) == n]
        assert all(children[w] for w in nodes)
        if n+2 <= DEPTH:
            count = sum(not any(children[v] for v in children[w]) for w in nodes)
            print(f'depth {n}: {count} of {len(nodes)} lack grandchildren')
    assert exclude(levels, children, 7, 1) == 149
    assert exclude(levels, children, 4, 3) == 81


if __name__ == '__main__':
    main()
