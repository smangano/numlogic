"""Three-state scanners and the separate M10 generator, circuit and orbit views."""

from itertools import combinations, permutations
from typing import Iterator

SCAN_FORMAT = "orbit-lab.scan.v1"
_STATES = range(3)


def _natural(value, name):
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")
    return value


def _decode(code):
    if _natural(code, "code") >= 6**6:
        raise ValueError("code must fit six base-six digits")
    return tuple(divmod(code // 6**i % 6, 2) for i in range(6))


def _flushes(table):
    # SmallMachineSlow.Flushes. The third emission must vanish from EVERY
    # starting state, which also covers every later zero by shifting the start.
    for q in _STATES:
        a, _ = table[2*q]
        b, _ = table[2*a]
        if table[2*b][1]:
            return False
    return True


def _table(code):
    rows = _decode(code)
    if not _flushes(rows):
        raise ValueError("scanner has a nonsilent zero tail")
    return rows


def transitions(code: int) -> list[list[int]]:
    """Return [destination, emission] for state q and bit b at index 2*q+b."""
    return [list(pair) for pair in _table(code)]


def _rename(rows, order):
    return tuple((order.index(dest), out) for q in order for dest, out in rows[2*q:2*q+2])


def _discovery_order(rows):
    order = [0]
    for q in order:  # Breadth first, visiting input 0 before input 1.
        for dest, _ in rows[2*q:2*q+2]:
            if dest not in order:
                order.append(dest)
    return order


def _canonical(code):
    rows = _table(code)
    order = _discovery_order(rows)
    if len(order) != 3:
        raise ValueError("scanner must have three reachable states")
    return _rename(rows, order)


def canonical_codes() -> Iterator[int]:
    """Enumerate in code order without using any orbit or proof data."""
    for code in range(6**6):
        rows = _decode(code)
        if _discovery_order(rows) == [0, 1, 2] and _flushes(rows):
            yield code


def family(code: int) -> str:
    """Ignore the start state only for grouping, as in SmallMachineWidthAudit."""
    rows = _table(code)
    least = min(_rename(rows, order) for order in permutations(_STATES))
    return "".join(str(2*dest + out) for dest, out in least)


def _tick(rows, x):
    state = result = 0
    for i in range(x.bit_length() + 2):
        state, out = rows[2*state + ((x >> i) & 1)]
        result |= out << i
    return result >> 1


def step(code: int, x: int) -> int:
    """Read low bits first, flush with two zeros and discard the first emission."""
    return _tick(_table(code), _natural(x, "input"))


def _history(rows, seed, ticks):
    states = [seed]
    for _ in range(ticks):
        states.append(_tick(rows, states[-1]))
    return states


def trace(code: int, seed: int, ticks: int) -> list[int]:
    """Return every state from tick zero to ticks, including any repeats."""
    return _history(_table(code), _natural(seed, "seed"), _natural(ticks, "ticks"))


def _ones(value):
    # Keep compatibility with Python 3.9.
    return bin(value).count("1")


class _Circuit:
    """Unroll one-hot state wires, with constants 0 and 1 at wire indices 0 and 1.

    Each cell shares its six transition conditions between emission and next
    state. Fold constants and combine OR inputs left to right in row order.
    Only gates feeding retained outputs count toward circuit size.
    """

    def __init__(self, rows, width):
        self.width = width
        self.outputs = []
        self.gates = []
        self.depth = [0] * (width + 2)
        # One bit per gate in each wire's ancestor set.
        self.ancestors = [0] * (width + 2)
        self.kinds = {"not": 0, "and": 0, "or": 0}
        state = [1, 0, 0]
        for i in range(width + 2):
            # The last two cells receive constant zero. An extension inserts
            # a variable cell before both of them.
            x = i + 2
            literals = (self._gate("not", x, 0), x) if i < width else (1, 0)
            next_state = [[], [], []]
            emits = []
            for j, (dest, out) in enumerate(rows):
                q, bit = state[j // 2], literals[j % 2]
                if q == 0 or bit == 0:
                    continue
                if q == 1:
                    match = bit
                elif bit == 1:
                    match = q
                else:
                    match = self._gate("and", q, bit)
                next_state[dest].append(match)
                if out:
                    emits.append(match)
            if i:
                self.outputs.append(self._combine(emits))
            state = [self._combine(terms) for terms in next_state]
            if i == width - 1:
                self.boundary = state

    def _gate(self, kind, a, b):
        mark = 1 << len(self.gates)
        self.gates.append((kind, a, b))
        self.kinds[kind] |= mark
        self.depth.append(1 + max(self.depth[a], self.depth[b]))
        self.ancestors.append(mark | self.ancestors[a] | self.ancestors[b])
        return len(self.depth) - 1

    def _combine(self, terms):
        if not terms:
            return 0
        if 1 in terms:
            return 1
        result = terms[0]
        for term in terms[1:]:
            result = self._gate("or", result, term)
        return result

    def cone(self, outputs):
        gates = 0
        for wire in outputs:
            gates |= self.ancestors[wire]
        return gates

    def counts(self):
        live = self.cone(self.outputs)
        return {f"count_{op}": _ones(live & gates) for op, gates in self.kinds.items()}

    def evaluate(self, columns, mask):
        # A column holds one bit per input assignment. The same gates also
        # evaluate a single input with mask = 1.
        wires = [0, mask, *columns]
        for kind, a, b in self.gates:
            if kind == "not":
                value = mask ^ wires[a]
            elif kind == "and":
                value = wires[a] & wires[b]
            else:
                value = wires[a] | wires[b]
            wires.append(value)
        return wires

    def truth(self):
        # Bit x of column i is input bit i of x. Each column consists of
        # alternating blocks of 2**i zeros and 2**i ones.
        mask = (1 << (1 << self.width)) - 1
        columns = []
        for i in range(self.width):
            shift = 1 << i
            columns.append((mask // ((1 << shift) + 1)) << shift)
        return self.evaluate(columns, mask)


def circuit_output(code: int, width: int, x: int) -> int:
    """Evaluate the width-input circuit, retaining all width+1 output bits."""
    if not _natural(width, "width") or _natural(x, "input").bit_length() > width:
        raise ValueError("input must fit a positive width")
    circuit = _Circuit(_canonical(code), width)
    bits = [(x >> i) & 1 for i in range(width)]
    wires = circuit.evaluate(bits, 1)
    return sum(wires[out] << i for i, out in enumerate(circuit.outputs))


def _extensions(rows):
    features = {}
    for width in range(3, 9):
        circuit = _Circuit(rows, width)
        truth = circuit.truth()
        live = {q for q, wire in enumerate(circuit.boundary) if truth[wire]}
        size = _ones(circuit.cone(circuit.outputs[-2:]))
        outputs = [truth[wire] for wire in circuit.outputs]
        if width > 3:
            n = width - 1
            half = 1 << n
            low = (1 << half) - 1
            if [word & low for word in outputs] != previous + [0]:
                raise ValueError("zero extension changed an output")
            features[f"n{n}_state_delta"] = len(live) - len(old_live)
            features[f"n{n}_state_changes"] = len(live ^ old_live)
            features[f"n{n}_cone_delta"] = size - old_size
            for i, name in enumerate(("first_flush", "old_top", "new_top"), n-1):
                before = previous[i] if i <= n else 0
                features[f"n{n}_{name}_flips"] = _ones(before ^ (outputs[i] >> half)) / half
        previous, old_live, old_size = outputs, live, size
    return features


def count_features(code: int) -> dict:
    """Compute only gate counts for the cheap fixed-circuit baseline."""
    return _Circuit(_canonical(code), 8).counts()


def _boolean(circuit):
    truth = circuit.truth()
    result = circuit.counts()
    result["depth"] = max(circuit.depth[wire] for wire in circuit.outputs)
    supports = []
    pairs = 1 << (circuit.width - 1)
    for i, output in enumerate(circuit.outputs):
        values = truth[output]
        # Compare the two ends of each Boolean cube edge once, masking
        # to the assignments where the flipped input bit is zero.
        changes = [_ones((values ^ (values >> (1 << b))) & ~truth[b+2])
                   for b in range(circuit.width)]
        supports.append({b for b, count in enumerate(changes) if count})
        result[f"sensitivity_{i}"] = sum(changes) / pairs
        result[f"ones_{i}"] = _ones(values) / (2 * pairs)
    result["dependencies"] = sum(map(len, supports))
    result["shared"] = sum(len(a & b) for a, b in combinations(supports, 2))
    return result


def _zeros(x):
    return max(map(len, bin(x)[2:].split("1"))) if x else 0


def _orbits(histories):
    repeats = sum(len(set(row)) < len(row) for row in histories)
    widths = [list(map(int.bit_length, row)) for row in histories]
    changes = [b - a for row in widths for a, b in zip(row, row[1:])]
    runs = [max(map(_zeros, row)) for row in histories]
    return {
        "repeated": repeats / len(histories),
        "censored": 1 - repeats / len(histories),
        "distinct_mean": sum(len(set(row)) for row in histories) / len(histories),
        "growth": sum(d > 0 for d in changes) / len(changes),
        "shrink": sum(d < 0 for d in changes) / len(changes),
        "peak_bits": max(map(max, widths)),
        "max_zero_run": max(runs),
        "mean_longest_zero_run": sum(runs) / len(runs),
    }


def features(code: int, view: str) -> dict[str, float]:
    """Measure a single view. Group membership and proof records stay outside."""
    rows = _canonical(code)
    if view == "G":
        return _extensions(rows)
    if view == "B":
        return _boolean(_Circuit(rows, 8))
    if view == "O":
        return _orbits([_history(rows, seed, 16) for seed in range(32)])
    if view == "R":
        return {f"{name}_{i}": item for i, row in enumerate(rows)
                for name, item in zip(("destination", "emission"), row)}
    raise ValueError("expected a single view G, B, O or R")
