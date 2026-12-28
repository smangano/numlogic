"""Canonical joint Moore readers for a fixed observation and a proposed partition."""

from dataclasses import dataclass, field


@dataclass(frozen=True)
class Moore:
    root: int
    step: tuple[tuple[int, int], ...]
    label: tuple[int, ...]

    def __post_init__(self):
        states = range(len(self.step))
        if (type(self.root) is not int or self.root not in states
                or len(self.label) != len(self.step)
                or any(type(v) is not int for v in self.label)
                or any(len(pair) != 2 for pair in self.step)
                or any(type(s) is not int or s not in states for pair in self.step for s in pair)):
            raise ValueError("invalid Moore reader")


@dataclass(frozen=True)
class Joint:
    """A minimized reader. Vertex IDs index moves. None marks a high zero."""

    root: int = field(default=0, init=False)
    step: tuple[tuple[int, int], ...]
    label: tuple[int | None, ...]
    moves: tuple[int, ...]

    @property
    def states(self):
        return len(self.step)

    def vertex(self, x: int) -> int:
        """Scan a natural number low bit first, with zero read as the empty word."""
        if type(x) is not int or x < 0:
            raise ValueError("expected a natural input")
        s = self.root
        while x:
            x, bit = divmod(x, 2)
            s = self.step[s][bit]
        v = self.label[s]
        if v is None:
            raise ValueError("canonical word reached an invalid output")
        return v


def _number(keys):
    ids = {}
    return tuple(ids.setdefault(key, len(ids)) for key in keys)


def normalize(observation: Moore, grouping: Moore, *, limit=None) -> Joint:
    """Minimize the joint partition including continuations of invalid prefixes."""
    return bounded_normalize(observation, grouping, limit=limit)[0]


def bounded_normalize(observation: Moore, grouping: Moore, *, limit=16_384) -> tuple[Joint, int]:
    """Return the joint reader and the largest automaton before minimization.

    Charge the input tables even for unreachable rows. The product itself
    is built on demand, stopping before adding an over-budget state.
    """
    peak = max(len(observation.step), len(grouping.step))
    if limit is not None and peak > limit:
        raise OverflowError("input reader too large")
    # Append in breadth-first order. Each output gets the ID of its first
    # canonical witness, with group names local to the observed move.
    queue = [(observation.root, grouping.root, True)]
    index = {queue[0]: 0}
    vertices = {}
    labels, steps = [], []
    for o, g, valid in queue:
        if valid:
            key = observation.label[o], grouping.label[g]
            labels.append(vertices.setdefault(key, len(vertices)))
        else:
            labels.append(None)
        targets = []
        for b in (0, 1):
            child = observation.step[o][b], grouping.step[g][b], bool(b)
            if child not in index:
                if limit is not None and len(queue) >= limit:
                    raise OverflowError("normalization product too large")
                index[child] = len(queue)
                queue.append(child)
            targets.append(index[child])
        steps.append(targets)

    # Each round refines by one more symbol of future behavior. First-occurrence
    # numbering on the reachable BFS order also gives BFS order on the quotient.
    block = _number(labels)
    while True:
        finer = _number((block[s], block[a], block[b]) for s, (a, b) in enumerate(steps))
        if finer == block:
            break
        block = finer
    representatives = {}
    for s, cls in enumerate(block):
        representatives.setdefault(cls, s)
    reps = representatives.values()
    joint = Joint(step=tuple((block[steps[s][0]], block[steps[s][1]]) for s in reps),
                  label=tuple(labels[s] for s in reps),
                  moves=tuple(move for move, _ in vertices))
    return joint, max(peak, len(queue))


def memory(observation: Moore, grouping: Moore) -> tuple[int, int, int]:
    """Joint states, fixed observation states and the increase after minimization."""
    total = normalize(observation, grouping).states
    fixed = normalize(observation, Moore(0, ((0, 0),), (0,))).states
    return total, fixed, total - fixed
