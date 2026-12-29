"""Independent finite audit of a total reader and its signed graph.

Inputs already use vertex IDs as labels, with None for an invalid ending.
The two return sets both refer to *starting* vertices. Intersect them once,
after propagation. An error must be investigated, never counted as exclusion.
"""
from collections import deque


def _check_id(value, size):
    if type(value) is not int or not 0 <= value < size:
        raise ValueError("invalid vertex or state ID")


def starts(step, label, minimum):
    """Labels realized by canonical inputs of width >= minimum, root 0.

    Kahn elimination on the reachable DFA peels off the vertices that admit
    only bounded prefix lengths. Their exact maxima follow in topological
    order. Every remaining vertex has a remaining predecessor, so walking
    backwards eventually finds a reachable cycle feeding it. Pumping that
    cycle gives arbitrarily long prefixes. Append a final 1 to obtain a
    positive canonical word. The empty word is the only width-zero input.
    """
    n = len(step)
    if n == 0 or len(label) != n or type(minimum) is not int or minimum < 0:
        raise ValueError("invalid reader dimensions or width")
    for row in step:
        if len(row) != 2:
            raise ValueError("expected binary transitions")
        for target in row:
            _check_id(target, n)

    # Count arcs from reachable states only, including duplicate successors.
    reachable = {0}
    stack = [0]
    degree = [0] * n
    while stack:
        state = stack.pop()
        for target in step[state]:
            degree[target] += 1
            if target not in reachable:
                reachable.add(target)
                stack.append(target)

    longest = [0] * n
    ready = deque(q for q in reachable if degree[q] == 0)
    while ready:
        state = ready.popleft()
        for target in step[state]:
            longest[target] = max(longest[target], longest[state] + 1)
            degree[target] -= 1
            if degree[target] == 0:
                ready.append(target)

    result = {label[0]} if minimum == 0 else set()
    for q in reachable:
        if degree[q] or longest[q] + 1 >= minimum:
            result.add(label[step[q][1]])
    if any(type(v) is not int or v < 0 for v in result):
        raise ValueError("missing or invalid canonical vertex label")
    return result


def possible(moves, edges, word):
    """Starting IDs of paths with one edge per symbol, labeled at source.

    Every vertex admits the empty suffix. For a nonempty suffix c+t, a
    starting vertex must emit c and have an edge to a viable start for t.
    No constraint on starting width is applied at intermediate vertices.
    """
    signs = {"G": 1, "S": -2, "Z": 0}
    n = len(moves)
    if n == 0 or any(type(m) is not int or m not in signs.values() for m in moves):
        raise ValueError("invalid vertex moves")
    incoming = [set() for _ in moves]
    for source, target in edges:
        _check_id(source, n)
        _check_id(target, n)
        incoming[target].add(source)
    viable = set(range(n))
    for symbol in reversed(word):
        if symbol not in signs:
            raise ValueError("unknown move symbol")
        viable = {p for q in viable for p in incoming[q] if moves[p] == signs[symbol]}
    return viable
