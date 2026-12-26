"""Independent replay of SmallMachine1494RecordTree and RawExample.

All reachable stacks at each small depth are enumerated without a limit
on seed width. The two integer traces use 1494's actual shifted tick.
"""
from SmallMachine1494Pairs import TABLE, scan

STUCK = 'ACACACBACB'
SEED = 3389809230694728483


def feed(w, bit):
    result = []
    for state in w:
        q, bit = TABLE['ABC'.index(state)][bit]
        result.append('ABC'[q])
    return ''.join(result)


def reachable(k):
    # Explore to closure. Prepending zero input bits leaves the root fixed.
    root = 'A' * k
    seen, queue = {root}, [root]
    for w in queue:
        for bit in (0, 1):
            nxt = feed(w, bit)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return seen


def normalized(w):
    z = 0
    for i, state in enumerate(w, 1):
        z = scan('ABC'.index(state), z)
        if i < len(w) and z.bit_length() > i:
            return False
    return z.bit_length() == len(w) + 1


def levels():
    previous = set()
    print('depth, reachable, normalized, leaves at preceding depth')
    for k in range(1, 12):
        orbit = reachable(k)
        nodes = {w for w in orbit if normalized(w)}
        parents = {feed(w, 0) for w in nodes}
        dead = previous - {w[1:] for w in parents}
        print(k, len(orbit), len(nodes), sorted(dead))
        if k > 1:
            assert all(w[0] == 'A' and w[1:] in previous for w in parents)
        if k < 11:
            assert not dead
        else:
            assert len(previous) == 6 and len(nodes) == 10 and dead == {STUCK}
            assert 'A' + STUCK not in orbit
        previous = nodes


def rows(r, k):
    x = r << k
    widths = [x.bit_length()]
    for _ in range(k):
        x = scan(0, x) >> 1
        widths.append(x.bit_length())
    return widths


def check():
    w = 'A' * 10
    for digit in reversed(f'{887:b}'):
        w = feed(w, int(digit))
    assert w == STUCK
    assert rows(887, 10) == [20, 18, 19, 20, 18, 19, 20, 18, 19, 20, 21]
    widths = rows(SEED, 505)
    assert (widths[0], max(widths[:-1]), widths[-1]) == (567, 579, 580)
    peak = 0
    records = []
    for t, w in enumerate(widths):
        if w > peak:
            records.append((t, w))
            peak = w
    print('strict records (time, width) including start:', records)


if __name__ == '__main__':
    levels()
    check()
