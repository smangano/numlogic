"""Shared definitions for the automaton-certificate searches.

A machine is a 3-state scanner given by its code.  rows[2*q + bit] = (next
state, emitted bit).  One tick F reads x low bit first followed by zeros and
drops the first emission.
"""

FAST = [23649, 13820, 40338, 14031, 40554, 1494, 13815, 13814, 40374, 14247, 315]
GROWERS = [11286, 23643, 28724, 1611, 20358]
CONTROLS = [14252, 9450]


def rows_of(code, n=3):
    rows = []
    for _ in range(2 * n):
        v = code % (2 * n)
        code //= 2 * n
        rows.append((v // 2, v & 1))
    return rows


def tick(rows, x):
    q = v = 0
    for i in range(x.bit_length() + 2):
        q, o = rows[2 * q + ((x >> i) & 1)]
        if i and o:
            v |= 1 << (i - 1)
    return v


def iterate(rows, x, g):
    for _ in range(g):
        x = tick(rows, x)
    return x


def comp_init(g):
    return (-1,) * g


def comp_step(rows, cs, bit):
    """g scanners in series.  Layer state -1 = has not read its first input
    (it is in state 0 and its first emission is dropped).  Returns the new
    state and the bit leaving the last layer, or None if nothing leaves."""
    new = list(cs)
    wire = bit
    for i, q in enumerate(cs):
        if wire is None:
            break
        dest, out = rows[2 * max(q, 0) + wire]
        new[i] = dest
        wire = None if q < 0 else out
    return tuple(new), wire


def canonical_dfas(n, prefix=()):
    """All n-state binary DFAs with every state reachable, one per
    isomorphism class: states are numbered in breadth-first order of first
    discovery.  Yields tuples f with f[2*s+b] = target.  `prefix` fixes the
    first few entries (used to split the work)."""
    f = list(prefix)
    top = max(prefix) if prefix else 0

    def rec(i, top):
        if i == 2 * n:
            if top == n - 1:
                yield tuple(f)
            return
        if i // 2 > top:          # state i//2 would be unreachable
            return
        # remaining slots must be able to discover the missing states
        if (n - 1 - top) > (2 * n - i):
            return
        for tgt in range(min(top + 1, n - 1) + 1):
            f.append(tgt)
            yield from rec(i + 1, max(top, tgt))
            f.pop()

    # validate prefix
    t = 0
    for i, tgt in enumerate(prefix):
        if i // 2 > t or tgt > t + 1 or tgt > n - 1:
            return
        t = max(t, tgt)
    yield from rec(len(prefix), t)
