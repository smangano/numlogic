"""Second replay of the 000 / 21 lookahead control.

Build edges from recursive projection, independently of the integer scanner.
Store the visible windows as a bit set at each boundary. The other Python
replay and the Lean proof store boundaries for each window instead.
"""

from symbolic_lifts import TR


def arcs(d):
    if not d:
        return [[(0,)] for _ in range(4)]
    prev = arcs(d - 1)
    return [[tuple((t << 1) | end for label, end in TR[p, s & 1]
                   for t in prev[label][s >> 1])
             for s in range(1 << d)] for p in range(4)]


def play(d, k):
    if not 0 <= k <= 6:
        raise ValueError('this replay packs at most 64 windows')
    graph = arcs(d)

    def back(mask, tag):
        return [0 if not row else mask[row[0]] if len(row) == 1
                else mask[row[0]] | mask[row[1]] for row in graph[tag]]

    assert all(len(x) <= 2 for row in graph for x in row)
    # One bit per possible queue, indexed in binary, oldest bit first.
    n = 1 << k
    masks = [(1 << n) - 1] * (1 << d)
    shift = n // 2

    def compact(x):
        # Both choices of the new bit must work, possibly with different replies.
        # Keep the even bits of the intersection, then remove their gaps.
        x &= x >> 1
        x &= 0x5555555555555555
        x = (x | x >> 1) & 0x3333333333333333
        x = (x | x >> 2) & 0x0f0f0f0f0f0f0f0f
        x = (x | x >> 4) & 0x00ff00ff00ff00ff
        x = (x | x >> 8) & 0x0000ffff0000ffff
        return (x | x >> 16) & 0xffffffff

    for round_no in range(1, n * (1 << d) + 2):
        left = back(back(back(masks, 0), 0), 0)
        right = back(back(masks, 1), 2)
        # Queue indices read oldest choice first, most significant bit first.
        new = ([compact(x) | (compact(y) << shift) for x, y in zip(left, right)]
               if k else [x & y for x, y in zip(left, right)])
        assert all((a & b) == b for a, b in zip(masks, new))
        seen = 0
        for m in new:
            seen |= m
        if new == masks or seen != (1 << n) - 1:
            counts = [sum((m >> i) & 1 for m in new) for i in range(n)]
            return new == masks, round_no, min(counts), max(counts), [i for i, c in enumerate(counts) if not c]
        masks = new
    raise AssertionError("descending iteration did not terminate")


if __name__ == "__main__":
    for depth, delay, expected in (
        (14, 0, (True, 6, 286, 286, [])),
        (15, 5, (False, 20, 0, 17521, [0b11011])),
        (15, 6, (True, 16, 496, 20828, [])),
    ):
        result = play(depth, delay)
        print(depth, delay, result)
        if result != expected:
            raise AssertionError("unexpected game result")
