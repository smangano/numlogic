"""Find price counterexamples by reading all low prefixes of a word.

Use when every input one is copied. Any prefix that will eventually be
followed by a one can be priced unconditionally in all active readers.
A graph limit is inconclusive. Only a concrete, rechecked example is used.
"""
from collections import deque
from functools import lru_cache
from . import scanner
from .d222ccolumns import scan


def prefix_test(table, dest, pay, fee, m=8, *, direct=False, limit=131072):
    """Return (status, number of labels, counterexample) at a fixed price."""
    if not all(table[j][1] for j in (1, 3, 5)):
        return 'needs trimming', 0, None

    def price(q, x):
        total = 0
        while x:
            i = 2*q+(x & 1)
            total += pay[i]
            q = dest[i]
            x >>= 1
        return total + fee[q]

    earlier = 1 if direct else m

    def check(x):
        v = scanner.orbit(table, x, m)
        if price(0, v[-1]) > max(price(0, y) for y in v[:earlier]):
            return x, m, tuple(v)
        return None

    for x in range(1 << m):
        bad = check(x)
        if bad:
            return 'failure', 0, bad

    @lru_cache(None)
    def step(qs, rs, bit):
        qnew, rnew, cost = [], [], []
        for i, r in enumerate(rs):
            edge = 2*r+bit
            rnew.append(dest[edge])
            cost.append(pay[edge])
            if i < m:
                q, bit = table[2*(qs[i] if i < len(qs) else 0)+bit]
                qnew.append(q)
        if len(rs) <= m:
            rnew.append(0)  # first raw output dropped
        return tuple(qnew), tuple(rnew), cost

    @lru_cache(None)
    def finish(qs, rs):
        # The prefix is followed by a single top bit. At each layer the
        # remaining input is nonempty, so no paid zero must be trimmed.
        y = 1
        costs = [price(rs[0], y)]
        for i, q in enumerate(qs):
            y = scan(table, q, y)
            costs.append(price(rs[i+1], y))
        return costs

    root = (), (0,)
    zero = (0,)*earlier
    labels = {root: [zero]}
    queue = deque([(root, zero, 0, 0)])
    count = 1
    while queue:
        state, delta, x, n = queue.popleft()
        if delta not in labels[state]:
            continue
        if n >= m:
            tail = finish(*state)
            if all(v+tail[m] > tail[i] for i, v in enumerate(delta)):
                bad = check(x | (1 << n))
                if bad is None:
                    raise AssertionError('product and actual trajectory disagree')
                return 'failure', count, bad
        if n >= 255:
            return 'length limit', count, None
        for b in (0, 1):
            qs, rs, cost = step(*state, b)
            final = cost[m] if len(cost) > m else 0
            update = tuple(v+final-(cost[i] if i < len(cost) else 0)
                           for i, v in enumerate(delta))
            bucket = labels.setdefault((qs, rs), [])
            if any(all(u >= v for u, v in zip(d, update)) for d in bucket):
                continue
            if count >= limit:
                return 'label limit', count, None
            bucket[:] = [d for d in bucket if any(u > v for u, v in zip(d, update))]
            bucket.append(update)
            queue.append(((qs, rs), update, x | (b << n), n+1))
            count += 1
    return 'closed', count, None
