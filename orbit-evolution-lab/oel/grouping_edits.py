"""Reader constructions for the grouping experiment. All draws use caller-owned streams."""

from collections import Counter
from itertools import combinations

from .grouping_reader import Joint, Moore


EDITS = ("redirect", "clone", "relabel", "preimage", "join")


def _check(size, limit):
    if size > limit:
        raise OverflowError("intermediate reader too large")


def fresh(rng, *, limit=16_384) -> Moore:
    """Draw the size, then the row-major successors, then independent labels."""
    n = rng.choice((1, 2, 4, 8, 16))
    _check(n, limit)
    step = tuple((rng.randrange(n), rng.randrange(n)) for _ in range(n))
    return Moore(0, step, tuple(rng.randrange(2) for _ in range(n)))


def uniform(parent, *, limit=16_384) -> Moore:
    """Read P_h(F(x)). Normalization supplies the other component m(x)."""
    _check(len(parent.step), limit)
    return Moore(0, parent.step, tuple(-1 if p is None else p[1] for p in parent.pairs))


def _pairs(left, right, limit):
    """Reachable synchronous product, with first low-first BFS witness per state."""
    _check(1, limit)
    roots = left.root, right.root
    index = {roots: 0}
    queue = [(roots, 0, 0)]
    outputs, steps = [], []
    for (a, b), x, depth in queue:
        i, j = left.label[a], right.label[b]
        if (i is None) != (j is None):
            raise ValueError("inconsistent canonical word domains")
        outputs.append((i, j, x))
        row = []
        for bit in (0, 1):
            pair = left.step[a][bit], right.step[b][bit]
            if pair not in index:
                _check(len(queue) + 1, limit)
                index[pair] = len(queue)
                queue.append((pair, x | (bit << depth), depth + 1))
            row.append(index[pair])
        steps.append(tuple(row))
    return tuple(steps), outputs


def distinction(parent: Joint, child: Joint, *, limit=16_384, with_peak=False):
    """Return canonical inputs together in exactly one partition, or None.

    A partition equality induces a bijection on reachable output labels.
    Check both directions, ignoring invalid endpoints but visiting their
    continuations. With with_peak=True also return the product state count.
    """
    steps, outputs = _pairs(parent, child, limit)
    forward, reverse = {}, {}
    witness = None
    for i, j, x in outputs:
        if i is None:
            continue
        other, y = forward.setdefault(i, (j, x))
        if other != j:
            witness = y, x
            break
        other, y = reverse.setdefault(j, (i, x))
        if other != i:
            witness = y, x
            break
    return (witness, len(steps)) if with_peak else witness


def _change(step, state, bit, rng):
    """Redirect one arc uniformly among all different targets."""
    row = list(step[state])
    target = rng.randrange(len(step) - 1)
    row[bit] = target + (target >= row[bit])
    step[state] = tuple(row)
    return row[bit]


def edit(kind, rng, parent, other=None, *, limit=16_384):
    """Return (raw reader or None if impossible, chosen operands).

    Parents are exact Products. Edit their normalized joint tables only.
    A former invalid endpoint reached on a canonical word after redirection
    gets spare label -1. Every result still needs independent normalization.
    """
    joint = parent.joint
    n = joint.states
    if kind == "preimage":
        edges = parent.edges
        degree = Counter(i for i, _ in edges)
        choices = [edge for edge in edges if degree[edge[0]] > 1]
        if not choices:
            return None, ()
        edge = rng.choice(choices)
        _check(len(parent.step), limit)
        return parent.split(edge), edge
    if kind == "join":
        if other is None:
            raise ValueError("join needs a second parent")
        step, outputs = _pairs(joint, other.joint, limit)
        width = len(other.joint.moves)
        labels = tuple(-1 if i is None else i * width + j for i, j, _ in outputs)
        return Moore(0, step, labels), ()

    _check(n + (kind == "clone"), limit)
    step = list(joint.step)
    labels = [-1 if i is None else i for i in joint.label]
    if kind == "redirect":
        if n < 2:
            return None, ()
        state, bit = rng.randrange(n), rng.randrange(2)
        target = _change(step, state, bit, rng)
        operands = state, bit, target
    elif kind == "clone":
        incoming = [[] for _ in range(n)]
        for source, row in enumerate(step):
            for bit, target in enumerate(row):
                incoming[target].append((source, bit))
        state = rng.choice([s for s in range(n) if incoming[s]])
        source, bit = rng.choice(incoming[state])
        # Copy before diverting the incoming arc, even for a self-loop.
        step.append(step[state])
        labels.append(labels[state])
        row = list(step[source])
        row[bit] = n
        step[source] = tuple(row)
        outgoing = rng.randrange(2)
        target = _change(step, n, outgoing, rng)
        operands = state, source, bit, outgoing, target
    elif kind == "relabel":
        if rng.randrange(2) == 0:
            counts = Counter(labels)
            choices = [s for s, i in enumerate(labels) if i != -1 and counts[i] > 1]
            if not choices:
                return None, ("split",)
            state = rng.choice(choices)
            labels[state] = len(joint.moves)
            operands = "split", state
        else:
            moves = joint.moves
            choices = [(i, j) for i, j in combinations(range(len(moves)), 2)
                       if moves[i] == moves[j]]
            if not choices:
                return None, ("merge",)
            a, b = rng.choice(choices)
            labels = [a if i == b else i for i in labels]
            operands = "merge", a, b
    else:
        raise ValueError("unknown reader edit")
    return Moore(joint.root, tuple(step), tuple(labels)), operands
