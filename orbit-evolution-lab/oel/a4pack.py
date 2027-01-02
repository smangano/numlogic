"""Construct A4's exact evidence format from a proposed paired-bit graph.

No target-specific constants, inferred arcs, or relaxations. This is a finder
helper. Lean independently checks every credited instance of the original rule.
"""
from collections import deque
from functools import lru_cache
import json
import sys

from . import d222tasks, scanner
from .examiner import validate_data
from .examsandbox import ExamError

CAP = 1 << 63


def parse(text):
    parts = text.split()
    if not parts or parts == ["NONE"]:
        raise ExamError("miss", "no graph")
    if len(parts) < 3 or not all(len(s) < 10 and s.isascii() and s.isdigit() for s in parts):
        raise ExamError("rejected", "expected nonnegative decimal entries")
    n, k, count, *body = map(int, parts)
    if not (3 <= n <= 4095 and 1 <= k < n and 8 <= count <= 4092 and
            len(body) == k + 4*count):
        raise ExamError("rejected", "invalid or oversized graph")
    finals = set(body[:k])
    edges = sorted(set(zip(*(iter(body[k:]),)*4)))
    if not (1 in finals and 0 not in finals and max(finals) < n and
            all(max(s, t) < n and max(i, j) <= 1 for s, i, j, t in edges)):
        raise ExamError("rejected", "invalid state, label or accepting set")
    for i in range(2):
        for j in range(2):
            for s in (0, i+1):
                if (s, i, j, j+1) not in edges:
                    raise ExamError("rejected", "missing mandatory shift edge")
    return n, sorted(finals), edges


def prices(n, edges):
    # The least nonnegative B must propagate the digit i backwards exactly
    # on partner-bit-zero arcs. A nonzero productive cycle will overflow.
    incoming = [[] for _ in range(n)]
    for s, i, j, t in edges:
        if not j:
            incoming[t].append((s, i))
    b = [0]*n
    todo = deque(range(n))
    queued = set(todo)
    while todo:
        t = todo.popleft()
        queued.remove(t)
        for s, i in incoming[t]:
            need = i + 2*b[t]
            if need >= CAP:
                raise ExamError("rejected", "zero-partner path requires a bound >= 2^63")
            if need > b[s]:
                b[s] = need
                if s not in queued:
                    queued.add(s)
                    todo.append(s)
    return b


def states(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def simulate(rows, n, finals, edges):
    """Greatest forward simulation, then a small reachable subset of witnesses."""
    dest = [[0]*4 for _ in range(n)]
    back = [[0]*n for _ in range(4)]
    moves = [[] for _ in range(n)]
    roots = set()
    for s, i, j, t in edges:
        digit = 2*i + j
        dest[s][digit] |= 1 << t
        back[digit][t] |= 1 << s
        moves[s].append((i, j, t))
        if s == 0:
            roots.add((t, rows[i][0], rows[j][0]))

    @lru_cache(maxsize=16384)
    def before(digit, end):
        result = 0
        for t in states(end):
            result |= back[digit][t]
        return result

    def flush(q):
        a, x = rows[2*q]
        return x + 2*rows[2*a][1]

    full = (1 << n)-1
    ends = sum(1 << u for u in finals)
    arcs, can = {}, {}
    queue = deque(sorted(roots))
    while queue:
        node = queue.popleft()
        if node in arcs:
            continue
        s, p, r = node
        options = full
        if ends & (1 << s):
            x, y = flush(p), flush(r)
            options = before(2*(x%2) + y%2, before(2*(x//2)+y//2, ends))
        can[node] = options
        arcs[node] = []
        for i, j, t in moves[s]:
            a, x = rows[2*p+i]
            b, y = rows[2*r+j]
            child = t, a, b
            arcs[node].append((2*x+y, child))
            if child not in arcs:
                queue.append(child)
    while True:
        changed = False
        for node, options in can.items():
            for d, child in arcs[node]:
                options &= before(d, can[child])
                if not options:
                    break
            if options != can[node]:
                can[node] = options
                changed = True
        if any(not (can[root] & 1) for root in roots):
            raise ExamError("rejected", "no simultaneous simulation for a required root")
        if not changed:
            break

    used = {key: 1 for key in roots}
    todo = deque((k, 0) for k in sorted(roots))
    evidence = []
    frequency = [0]*n
    while todo:
        node, u = todo.popleft()
        evidence.append([*node, u, 0])
        if len(evidence) + len(edges) > 4092:
            raise ExamError("resource", "selected simulation exceeds row budget")
        for d, child in arcs[node]:
            choices = can[child] & dest[u][d]
            old = used.get(child, 0)
            v = next(states(choices & old or choices))
            frequency[v] += 1
            if not (old & (1 << v)):
                used[child] = old | (1 << v)
                todo.append((child, v))
    return sorted(range(n), key=lambda i: -frequency[i]), evidence


def construct(code, text):
    n, finals, edges = parse(text)
    rows = scanner.table(d222tasks.rows(code))
    b = prices(n, edges)
    seeds, seen = [], set()
    x = 0
    while x not in seen:
        if len(seeds) == 4096 or x >= CAP:
            raise ExamError("resource", "orbit of zero exceeds data budget")
        seeds.append(x)
        seen.add(x)
        x = scanner.tick(rows, x)
    mult = max(max(seeds), max(i + 2*b[t] - b[s] for s, i, j, t in edges if j))
    if mult >= CAP:
        raise ExamError("resource", "multiplier exceeds data budget")
    order, evidence = simulate(rows, n, finals, edges)
    data = [seeds, [mult, *b], finals, order] + list(map(list, edges)) + evidence
    return validate_data(data)


if __name__ == "__main__":
    try:
        output = dict(status="candidate", data=construct(int(sys.argv[1]), sys.stdin.read()))
    except ExamError as exc:
        output = dict(status=exc.status, diagnostic=str(exc))
    print(json.dumps(output, separators=(",", ":")))
