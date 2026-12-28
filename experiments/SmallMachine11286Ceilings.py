"""Check the complete final languages dumped by SmallMachine11286Ceilings.cpp.

No input width cutoff. Unroll every path before the terminal zero loop.
Verify each claimed periodic point and every sharpness witness directly.
"""
from SmallMachine11286Frequency import MASKS, tick
from SmallMachine11286Multiplicity import multiplicity


def integers(rows):
    # Terminal zero loops can only supply more padding. All other paths
    # must end before a repeated state. Fail if this is not so.
    dead, = [i for i, row in enumerate(rows) if row == (i, i, 0)]
    pad, = [i for i, row in enumerate(rows) if row == (i, dead, 1)]
    words = [(0, 0)]
    found = set()
    for i in range(len(rows)+1):
        more = []
        for q, x in words:
            if q == pad:
                found.add(x)
            elif q != dead:
                for b, dest in enumerate(rows[q][:2]):
                    more.append((dest, x+(b << i)))
        if not more:
            return found
        words = more
    raise AssertionError('Unresolved nonterminal path')


def graphs():
    with (MASKS.parent/'ceilings.txt').open() as f:
        for k, depth in enumerate((13, 31, 128)):
            for n in (depth-1, depth):
                tag, kk, nn, size = f.readline().split()
                assert tag == 'graph' and int(kk) == k and int(nn) == n
                rows = [tuple(map(int, f.readline().split())) for _ in range(int(size))]
                for a, b, flag in rows:
                    assert 0 <= a < len(rows) and 0 <= b < len(rows)
                    assert flag in (0, 1) and flag == rows[a][2]
                yield k, n, integers(rows)
        assert not f.read().strip()


def check(x, n, k):
    for _ in range(n):
        assert multiplicity(x) <= k
        x = tick(x)
    return x


def main():
    data = graphs()
    for k, n, old in data:
        kk, nn, live = next(data)
        assert kk == k and nn == n+1 and live < old
        assert len(live) == (2, 40, 52)[k] and old-live == {(14, 64, 472)[k]}
        assert {tick(x) for x in live} == live
        for x in live:
            check(x, nn, k)
        for x in old-live:
            assert multiplicity(check(x, n, k)) > k
        print("ceiling, sharp depth, #points, #last failures, example",
              k, nn, len(live), len(old-live), min(old-live))
        while live:
            start = x = min(live)
            cycle = []
            while x in live:
                live.remove(x)
                cycle.append(x)
                x = tick(x)
            assert x == start
            print("  minimum, period, max D, maximum", start, len(cycle),
                  max(map(multiplicity, cycle)), max(cycle))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")
    main()
