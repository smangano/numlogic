"""Independent replay of the 1494 pair bound. See notes/1494-arrivals.md.

Use integer words and check a potential on every edge instead of searching
for a fastest cycle. Run with python3 -B experiments/SmallMachine1494Pairs.py.
"""

# State, then input bit, gives (next state, emitted bit).
TABLE = (((0, 0), (1, 1)), ((2, 1), (0, 0)), ((0, 1), (0, 0)))


def byte(q, n):
    y = 0
    for i in range(8):
        q, b = TABLE[q][(n >> i) & 1]
        y |= b << i
    return q, y


LOOKUP = [[byte(q, n) for n in range(256)] for q in range(3)]


def scan(q, x):
    """Scan from q with all high bits zero, before dropping the first bit."""
    pos = y = 0
    while x or q:
        q, out = LOOKUP[q][x & 255]
        y |= out << pos
        pos += 8
        x >>= 8
    return y


def walk(tops, moves):
    for move in moves:
        out = set()
        for x in tops:
            size = x.bit_length() + (2 if move == 'G' else -1)
            for q in range(3):
                y = scan(q, x)
                if y.bit_length() == size:
                    # An empty top after a shrink exposes one lower bit.
                    out.add(y if y else 1)
        tops = out
    return tops


def extend(tops):
    """Enumerate a short gap followed by r full gaps, through extinction."""
    for a in (1, 2, 3):
        path = walk(tops, 'S' + 'G' * (a - 1))
        for r in range(13):
            if not path:
                break
            if r == 12:
                raise ValueError('unexpected survivor at twelve full gaps')
            yield (a, r), path
            path = walk(path, 'SGGG')


def score(block):
    a, r = block
    return 9 * (r + a - 3) - 2 * (4 * r + a)


def run():
    print('j, survivors after GGG Cj and GGG Cj Cj')
    for j in range(1, 11):
        word = 'SGG' + 'SGGG' * j
        one = walk({1}, 'GGG' + word)
        two = walk(one, word)
        print(j, len(one), len(two))
        if bool(one) != (j <= 9) or bool(two) != (j <= 5):
            raise ValueError('control mismatch')

    states = dict(extend({1}))
    edges = {(a, b) for a, tops in states.items() for b, _ in extend(tops)}
    print(len(states), 'blocks and', len(edges), 'pairs')
    if (len(states), len(edges)) != (34, 320) or (3, 10) not in states:
        raise ValueError('block or pair mismatch')

    # Sum score(b) <= p(b) - p(a) along a walk. A cycle of zero score
    # requires equality on every edge, and survives source/sink pruning.
    p = {a: max(0, score(a)) for a in states}
    tight = set()
    for a, b in edges:
        slack = p[b] - p[a] - score(b)
        if slack < 0:
            raise ValueError(('failed potential', a, b))
        if slack == 0:
            tight.add((a, b))
    while tight:
        inside = {a for a, _ in tight} & {b for _, b in tight}
        kept = {(a, b) for a, b in tight if a in inside and b in inside}
        if kept == tight:
            break
        tight = kept
    print('tight edges after pruning', sorted(tight))
    if tight != {((3, 6), (3, 6))}:
        raise ValueError('unexpected equality case')


if __name__ == '__main__':
    run()
