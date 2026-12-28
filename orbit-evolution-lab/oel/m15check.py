"""Finite checks on the M15 remainder system, independent of the producer.

Use phase numbers and block names from SmallMachine13814Phase. Words are
read low bit first. Gain witnesses give the pair *before restoration*.
Motion witnesses give the pair before a tick. No search or advice is here.
"""
from collections import deque
from functools import lru_cache


# Each row is (next state, emission). Start B instead of A to complement
# the first input: it selects the same successor and that emission is dropped.
_ROWS = (((1, 0), (2, 0)), ((2, 1), (1, 1)), ((2, 0), (0, 1)))
_START = (0, 1, 0, 1, 1, 1)
_BLOCKS = {"V": (2, (23, 9, 21, 26, 29, 11)),
           "W": (3, (15, 21, 27, 29, 11, 23))}
_END = 2
_ACCEPT = (2, False, _END, _END)


def _result(states, reason, witness=None, **extras):
    return dict(ok=witness is None, states=states, reason=reason,
                witness=witness, **extras)


def _reader(reader):
    if (type(reader) not in (list, tuple) or len(reader) != 4 or
            any(type(n) is not int for n in reader)):
        raise ValueError("reader must be (a,m,r,beta)")
    a, m, r, beta = reader
    if a not in (0, 1) or not 1 <= m <= 10 or not 0 <= r < m or beta not in (0, 1):
        raise ValueError("unsupported reader parameters")
    return a, m, r, beta


def _block(block):
    if type(block) is not str or block.upper() not in _BLOCKS:
        raise ValueError("unknown block")
    return _BLOCKS[block.upper()]


def _counter(s, bit):
    """Deterministic (new state, cost) on a known real cell."""
    return (1 - s, 0) if bit else (1, s)


def check_removal(block):
    """Classify change D(after removal) - D(before) on every upper word."""
    shift, digits = _block(block)
    deltas = set()
    for phase, digit in enumerate(digits):
        s, cost = phase % 2, 0
        for j in range(5):
            s, charge = _counter(s, (digit >> j) & 1)
            cost += charge
            if j + 1 == digit.bit_length():
                deltas.add(-cost)  # empty upper word, canonical short digit
        # For nonempty upper words every prefix cell counts. Once the two
        # counters are in the same state, every future charge cancels.
        if s != (phase + shift) % 2:
            raise RuntimeError("block fails to synchronize counter states")
        deltas.add(-cost)
    if len(deltas) != 1:
        raise RuntimeError("block has nonconstant cost")
    return _result(6, "all prefix costs agree and suffix states coincide",
                   delta=deltas.pop())


def check_gain(reader, block, k=1):
    """Verify m(lower(block,p)) >= m(p) + k with the reader's high zeros."""
    a, m, r, beta = _reader(reader)
    shift, digits = _block(block)
    if type(k) is not int or k < 1:
        raise ValueError("expected positive gain")
    if beta:
        return _result(1, "reader undefined on zero", [0, 0])
    for i in range(6):
        j = (i - shift) % 6
        first = (r - a*j) % m
        # A hit in the inserted prefix caps the new position even when
        # the old one is arbitrarily high.
        if any(not ((digits[j] >> t) & 1) for t in range(first, 5, m)):
            return _result(i + 1, "early match", [i, (1 << 5) - 1])
        old, new = (r - a*i) % m, (first - 5) % m
        if old != new:
            # Make the old position high but leave a zero in the new class.
            u = ((1 << (5 + m)) - 1) ^ (1 << new)
            return _result(i + 1, "different suffix positions", [i, u])
        if k > 5:
            return _result(i + 1, "insufficient gain", [i, 0])
    return _result(6, "prefix skipped and suffix positions agree")


def _choices(s, bit):
    # Non-deterministically mark the last one, guessing END initially for
    # the empty word. Only a guess at the actual last one can accept.
    if bit is None:  # dropped scanner output
        yield s, 0
    elif s == _END:
        if not bit:
            yield _END, 0
    else:
        yield _counter(s, bit)
        if bit:
            yield _END, 0


def _edges(node):
    scanner, drop, before, after = node
    for x in (0, 1):
        successor, y = _ROWS[scanner][x]
        if drop:
            y = None
        for b, cost_x in _choices(before, x):
            for c, cost_y in _choices(after, y):
                yield x, y, (successor, False, b, c), cost_y - cost_x


@lru_cache(maxsize=1)
def _product():
    """Build the weighted tick graph and its equal-cost subgraph.

    Accept only once both counters have finished and the scanner can
    silently absorb zeros forever. Every padded path ending there encodes
    an ordinary tick with weight D(after)-D(before), and every tick has
    such a path. The graph has at most 3*2*3*3 nodes.
    """
    roots = [[(s, True, b, c) for b in (i % 2, _END)
              for c in ((i + 1) % 2, _END)] for i, s in enumerate(_START)]
    graph = {}
    todo = [node for group in roots for node in group]
    while todo:
        node = todo.pop()
        if node not in graph:
            graph[node] = tuple(_edges(node))
            todo.extend(end for _, _, end, _ in graph[node])

    # Maximum weight of a completion from each coaccessible node. A
    # positive cycle would prevent stabilization and must fail closed.
    h = {_ACCEPT: 0}
    for _ in range(len(graph)):
        old = h.copy()
        for node, edges in graph.items():
            for _, _, end, weight in edges:
                if end in old and (node not in h or old[end] + weight > h[node]):
                    h[node] = old[end] + weight
        if h == old:
            break
    else:
        raise RuntimeError("positive cycle in tick comparison")
    if any(max(h[s] for s in group if s in h) > 0 for group in roots):
        raise RuntimeError("positive tick cost")
    # From a zero-potential start, a zero-weight accepting path must
    # saturate every potential inequality, and conversely by telescoping.
    tight = {s: [(x, y, t) for x, y, t, w in graph[s] if
                 t in h and h[s] == w + h[t]] for s in h}
    starts = [[s for s in group if h.get(s) == 0] for group in roots]
    return len(graph), starts, tight


def check_tick():
    """Prove D(after) <= D(before) on all ticks, including input zero."""
    size, _, _ = _product()
    return _result(size, "all accepting paths have nonpositive cost")


def check_motion(reader):
    """Check |reader(after)-reader(before)| = 1 on all equal-cost ticks."""
    a, m, r, beta = _reader(reader)
    if beta:
        return _result(1, "reader undefined on zero", [0, 0])
    _, roots, graph = _product()
    states = 0
    for i, group in enumerate(roots):
        # At raw wire j we compare input j and (after the dropped bit)
        # output j-1. Count cells up to but excluding each first match.
        pos_x = (r - a*i) % m
        pos_y = (r - a*((i + 1) % 6) + 1) % m
        initial = [(s, 0, True, True, 0) for s in group]
        seen = set(initial)
        todo = deque((state, 0, 0) for state in initial)
        while todo:
            state, length, word = todo.popleft()
            node, j, waiting_x, waiting_y, lag = state
            states += 1
            if not waiting_x and not waiting_y:
                if abs(lag) == 1:
                    continue
                if node == _ACCEPT:
                    return _result(states, "non-unit motion", [i, word])
            for x, y, end in graph[node]:
                wx = waiting_x and not (j == pos_x and x == beta)
                wy = waiting_y and not (j == pos_y and y == beta)
                d = lag + int(wy and y is not None) - int(wx)
                # Before either match the offset is 0 or -1. Afterwards
                # it is monotone away from the initial offset until fixed.
                # Crossing +/-2 therefore rules out a final unit change.
                nxt = end, (j + 1) % m, wx, wy, min(2, max(-2, d))
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append((nxt, length + 1, word | (x << length)))
    return _result(states, "no non-unit motion on tight tick paths")
def fold_gain(reader, block):
    """Sufficient all-word check for canonical count, last and run folds.

    None means unsupported. Prefix must have a hit both when isolated and
    when padded. Runs may merge at the join but lose at most one run.
    A nonempty high mask shifts last by exactly five, even if it has gaps.
    """
    kind, *args = reader
    a, m, r, bit = _reader(args)
    if kind not in ("count", "last", "runs"):
        raise ValueError(kind)
    shift, digits = _block(block)
    for i, digit in enumerate(digits):
        if (5 + a*i - a*((i+shift) % 6)) % m:
            return None
        for n in (digit.bit_length(), 5):
            mask = sum(1 << j for j in range(n)
                       if (a*i+j) % m == r and (digit >> j) & 1 == bit)
            if not mask:
                return None
            if kind == "runs" and mask & 16 and (mask & ~(mask >> 1)).bit_count() < 2:
                return None
    return _result(12, "suffix shifts exactly and the prefix adds at least one")
