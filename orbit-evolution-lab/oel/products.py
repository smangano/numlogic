"""All-input product certificates. See PRODUCTS.md for the state invariants.

Each product defines a finite machine on low-first prefixes. The producer
explores that machine, while the referee checks a supplied induction table.
Neither needs the names of any scanners or reference proofs.
"""

from dataclasses import dataclass
from typing import Callable


MAX_STATES = 50_000


class Counterexample(ValueError):
    """An actual canonical word violates the submitted obligation."""

    def __init__(self, x):
        self.x = x
        super().__init__(f"counterexample on a {x.bit_length()}-bit input")


def _nat(value, limit):
    return type(value) is int and 0 <= value <= limit


def _horizon(delay, period):
    if not (_nat(delay, 7) and _nat(period, 8) and 1 <= period <= 8 - delay):
        raise ValueError("expected delay >= 0, period > 0 and sum <= 8")


def validate(args):
    """Validate a total, letter-to-letter binary rank, started in state zero."""
    if type(args) is not dict or set(args) != {"rank", "delay", "period"}:
        raise ValueError("expected rank, delay and period")
    _horizon(args["delay"], args["period"])
    table = args["rank"]
    if type(table) is not list or not 2 <= len(table) <= 32 or len(table) % 2:
        raise ValueError("rank requires two rows per state for 1 to 16 states")
    for row in table:
        if (type(row) is not list or len(row) != 2 or
                not _nat(row[0], len(table) // 2 - 1) or not _nat(row[1], 1)):
            raise ValueError("invalid rank transition")


@dataclass(frozen=True)
class _Product:
    # The first component is 1 at a legal stopping point, including the root.
    initial: tuple
    advance: Callable
    accepts: Callable
    padding: int
    binding: list

    def fails(self, state):
        if state[0] == 0:
            return False
        for _ in range(self.padding):
            state = self.advance(state, 0, True)
        return not self.accepts(state)


def _scanner(rows):
    """Validate the two-zero flush assumption used by every product."""
    if type(rows) not in (tuple, list) or len(rows) != 6:
        raise ValueError("invalid scanner")
    for row in rows:
        if (type(row) not in (tuple, list) or len(row) != 2 or
                not _nat(row[0], 2) or not _nat(row[1], 1)):
            raise ValueError("invalid scanner row")
    for q in range(3):
        for _ in range(3):
            q, bit = rows[2*q]
        if bit:
            raise ValueError("nonsilent zero tail")
    return [2*q+b for q, b in rows]


def _wire(rows, q, bit):
    # -1 means awaiting the first input. None is a missing wire, not a zero.
    if bit is None:
        return q, None
    dest, out = rows[2 * max(q, 0) + bit]
    return dest, None if q < 0 else out


def _return_product(rows, delay, period, memory, update, allowed, binding):
    """Compare streams delayed by one position per application of the tick."""
    _horizon(delay, period)
    depth = delay + period

    def advance(state, bit, padding):
        _, equal, queue, *rest = state
        wires = [bit]
        layers = []
        for q in rest[:depth]:
            dest, out = _wire(rows, q, wires[-1])
            layers.append(dest)
            wires.append(out)
        # At clock t the last layer supplies bit t-depth. Match this with
        # the bit emitted period clocks earlier by layer delay (possibly x).
        if wires[-1] is not None and wires[-1] != queue >> (period-1):
            equal = 0
        if wires[delay] is not None:
            queue = (2 * queue + wires[delay]) % (1 << period)
        new = update(rest[depth:], bit, wires[1], padding)
        return (bit, equal, queue, *layers, *new)

    return _Product((1, 1, 0) + (-1,) * depth + memory, advance,
                    lambda state: state[1] or allowed(state),
                    2 * depth, _scanner(rows) + [delay, period] + binding)


def _binary(rows, args):
    validate(args)
    rank = args["rank"]

    def update(memory, bit, out, padding):
        source, image, pending, full, trimmed = memory
        if padding:
            digit = 0
        else:
            source, digit = rank[2*source + bit]
        if out is not None:
            # F(x) arrives one clock after x. Compare with the pending digit
            # of R(x), keeping the most significant difference seen so far.
            image, other = rank[2*image + out]
            full = (other - pending) or full
            # If no further 1 arrives, the current high zeros of F(x) are
            # padding. If another 1 arrives, they belonged to the word.
            trimmed = full if out else (-pending or trimmed)
        return source, image, digit, full, trimmed

    return _return_product(rows, args["delay"], args["period"], (0,)*5,
                           update, lambda state: state[-1] < 0,
                           [0] + [2*q+b for q, b in rank])


def _terminal(rows, floor, delay, period, mark):
    if (not _nat(floor, 64) or type(mark) not in (tuple, list) or
            len(mark) != 2 or not all(_nat(b, 1) for b in mark)):
        raise ValueError("expected floor in 0..64 and two mark bits")

    def update(memory, bit, out, padding):
        run, = memory
        if not padding and run <= floor:
            run = run + 1 if mark[bit] else 0
        return (run,)

    # Once a run exceeds the floor, this prefix and every extension are
    # outside the terminal obligation. Ignore padding even on the empty word.
    return _return_product(rows, delay, period, (0,), update,
                           lambda state: state[-1] > floor,
                           [1, floor, *mark])


def _projection(rows, target):
    """The left drops a bit after F, the right drops one before G."""
    def advance(state, bit, padding):
        _, equal, left, right, phase = state
        left, a = _wire(rows, left, bit)
        right, b = _wire(target, right, bit if phase else None)
        # Clocks 0 and 1 discard a wire on each side, in opposite orders.
        if b is not None and a != b:
            equal = 0
        return bit, equal, left, right, 1

    return _Product((1, 1, -1, -1, 0), advance, lambda state: state[1],
                    4, _scanner(rows) + [0, 0, 2] + _scanner(target))


def _generate(product):
    """Breadth-first exploration. Keep a path for an exact refutation."""
    states = [product.initial]
    index = {product.initial: 0}
    parent = [None]
    edges = []
    for i, state in enumerate(states):
        if product.fails(state):
            x = 0
            while i:
                i, bit = parent[i]
                x = 2*x + bit
            raise Counterexample(x)
        edge = []
        for bit in (0, 1):
            nxt = product.advance(state, bit, False)
            if nxt not in index:
                if len(states) >= MAX_STATES:
                    raise ValueError("product state limit exceeded")
                index[nxt] = len(states)
                states.append(nxt)
                parent.append((i, bit))
            edge.append(index[nxt])
        edges.append(edge)
    return {"binding": product.binding, "states": list(map(list, states)), "edges": edges}


def _check(product, evidence):
    """Check the supplied closure inductively, without calling the producer."""
    if type(evidence) is not dict or set(evidence) != {"binding", "states", "edges"}:
        raise ValueError("expected product binding, states and edges")
    binding = evidence["binding"]
    if (type(binding) is not list or any(type(x) is not int for x in binding)
            or binding != product.binding):
        raise ValueError("wrong product claim or scanner")
    states, edges = evidence["states"], evidence["edges"]
    if (type(states) is not list or type(edges) is not list or
            len(states) != len(edges) or not 1 <= len(states) <= MAX_STATES):
        raise ValueError("invalid product table size")
    for s, e in zip(states, edges):
        if (type(s) is not list or len(s) != len(product.initial)
                or any(type(n) is not int for n in s) or type(e) is not list
                or len(e) != 2 or any(not _nat(j, len(states)-1) for j in e)):
            raise ValueError("malformed state or edge")
    if tuple(states[0]) != product.initial:
        raise ValueError("wrong initial state")
    # Only execute transitions on states already justified by a path from
    # the root, so forged rows can never serve as array indices.
    reached, todo = {0}, [0]
    while todo:
        i = todo.pop()
        state = tuple(states[i])
        if product.fails(state):
            raise ValueError("failed product endpoint")
        for bit, j in enumerate(edges[i]):
            if product.advance(state, bit, False) != tuple(states[j]):
                raise ValueError("product transition is not closed")
            if j not in reached:
                reached.add(j)
                todo.append(j)
    if len(reached) != len(states) or len(set(map(tuple, states))) != len(states):
        raise ValueError("unreachable or repeated product state")


def produce(rows, args):
    return _generate(_binary(rows, args))


def check(rows, args, evidence):
    _check(_binary(rows, args), evidence)


def terminal(rows, floor, delay, period, mark=(1, 0)):
    return _generate(_terminal(rows, floor, delay, period, mark))


def check_terminal(rows, floor, delay, period, evidence, mark=(1, 0)):
    _check(_terminal(rows, floor, delay, period, mark), evidence)


def projection(rows, target):
    return _generate(_projection(rows, target))


def check_projection(rows, target, evidence):
    _check(_projection(rows, target), evidence)
