"""Validation products for scanners with locally checkable width changes.

The forward product retains the output reader at the last emitted one.
The independent one-tick coverage proof uses backwards emptiness guesses.
No sample or supplied transition graph is used to construct the edges.
"""

from dataclasses import dataclass

from .coverage import Reader, produce
from .grouping_reader import Joint, Moore
from .scanner import table, tick


@dataclass(frozen=True)
class Product:
    joint: Joint
    step: tuple
    pairs: tuple
    witnesses: tuple  # (source, destination, canonical input)

    @property
    def edges(self):
        return tuple((i, j) for i, j, _ in self.witnesses)

    def split(self, edge):
        """Separate one source class according to its actual successor."""
        return Moore(0, self.step, tuple(
            -1 if pair is None else 2*pair[0] + int(pair == edge) for pair in self.pairs))


def scanner(code):
    if type(code) is not int or not 0 <= code < 6**6:
        raise ValueError("expected a six-row code")
    return table([list(divmod(code // 6**i % 6, 2)) for i in range(6)])


def _emit(rows, joint, key, bit):
    q, source, raw, trimmed = key
    dest = joint.step[source][bit]
    if q is None:  # drop only the very first wire
        return rows[bit][0], dest, raw, trimmed
    state, a = rows[2*q+bit]
    raw = joint.step[raw][a]
    return state, dest, raw, raw if a else trimmed


def product(code, joint, limit=16_384):
    """Read (class(x), class(F(x))) on every canonical word, including zero."""
    rows = scanner(code)
    root = (None, joint.root, joint.root, joint.root)
    seen = {root: 0}
    queue = [(root, 0, 0)]
    pairs, steps, witnesses = [], [], {}
    for key, x, depth in queue:
        u = joint.label[key[1]]
        pair = None
        if u is not None:
            # Finish a copy of the state. The prefix may still be extended.
            finish = _emit(rows, joint, _emit(rows, joint, key, 0), 0)
            v = joint.label[finish[3]]
            if v is None:
                raise ValueError("invalid trimmed output")
            pair = (u, v)
            witnesses.setdefault(pair, x)
        pairs.append(pair)
        targets = []
        for bit in (0, 1):
            child = _emit(rows, joint, key, bit)
            if child not in seen:
                if len(seen) >= limit:
                    raise OverflowError("forward product too large")
                seen[child] = len(seen)
                queue.append((child, x | (bit << depth), depth + 1))
            targets.append(seen[child])
        steps.append(tuple(targets))
    return Product(joint, tuple(steps), tuple(pairs),
                   tuple((i, j, x) for (i, j), x in sorted(witnesses.items())))


def _terminal(rows, q):
    raw = 0
    for i, bit in enumerate((1, 0, 0)):
        q, a = rows[2*q+bit]
        raw |= a << i
    return raw


def move_pairs(rows, joint):
    """Finite premises of OELGrouping.MoveCheck, independent of the graph."""
    tail = [_terminal(rows, q) for q in range(3)]
    if any(not tail[q] and not bit for q, bit in rows):
        raise ValueError("unsupported disappearing suffix")
    for x in (0, 1):
        if joint.moves[joint.vertex(x)] != tick(rows, x).bit_length() - x.bit_length():
            raise ValueError("false move on a short input")
    pairs = [(rows[b][0], joint.step[joint.root][b]) for b in (0, 1)]
    pairs = list(dict.fromkeys(pairs))
    seen = set(pairs)
    for q, u in pairs:
        i = joint.label[joint.step[u][1]]
        if i is None or joint.moves[i] != tail[q].bit_length() - 2:
            raise ValueError("false move on a terminal pair")
        for b in (0, 1):
            child = rows[2*q+b][0], joint.step[u][b]
            if child not in seen:
                seen.add(child)
                pairs.append(child)
    return tuple(pairs)


def certify(code, joint, witnesses, *, limit=None):
    """Check the actual observation, every included edge and all omissions."""
    rows = scanner(code)
    pairs = move_pairs(rows, joint)
    graph = {}
    for i, j, x in witnesses:
        if type(i) is not int or type(j) is not int or (i, j) in graph:
            raise ValueError("invalid or repeated edge")
        if (joint.vertex(x), joint.vertex(tick(rows, x))) != (i, j):
            raise ValueError("false edge witness")
        graph[i, j] = joint.moves[i]
    # Invalid outputs belong only to noncanonical intermediate words.
    reader = Reader(0, joint.step, ((1, 1),)*joint.states, (0,)*joint.states,
                    tuple(v if v is not None else 0 for v in joint.label))
    _, cuts = produce(code, reader, range(joint.states), graph, limit=limit)
    return pairs, cuts
