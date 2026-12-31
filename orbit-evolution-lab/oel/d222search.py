"""Size-ordered, offline D2.22a proposals. The sole task input is six rows."""
from itertools import combinations_with_replacement, count, islice
from math import gcd

from . import priced, scanner

BUDGETS = (2048, 20480)
REGISTERS = (("last", 2), ("index", 2), ("parity", 2), ("state", 3))
DIGITS = ("zero", "one")
ALPHABET = DIGITS + tuple(f"{when}:{name}={v}" for name, n in REGISTERS
                          for v in range(n) for when in (*DIGITS, "end"))


def proposals():
    """Unit multiplicities are syntax. Charge both strides even on equivalent terms."""
    for size in count():
        for terms in combinations_with_replacement(range(len(ALPHABET)), size):
            yield terms, 1
            yield terms, 2


def features(table, x):
    """Counts on canonical words. Return width followed by the 29 counters."""
    counts = [0] * (1+len(ALPHABET))
    counts[0] = x.bit_length()
    last = parity = state = 0
    for i in range(counts[0]+1):
        end = i == counts[0]
        b = 2 if end else (x >> i) & 1
        if not end:
            counts[1+b] += 1
        j = 3
        for value, (_, n) in zip((last, i % 2, parity, state), REGISTERS):
            counts[j + 3*value + b] += 1
            j += 3*n
        if not end:
            last, parity, state = b, parity ^ b, table[2*state + b][0]
    return counts


def differences(table, gap):
    """On each small input, subtract the initial features from the later ones."""
    return [tuple(t-s for s, t in zip(features(table, x),
                                      features(table, scanner.orbit(table, x, gap)[-1])))
            for x in range(256)]


def compile_price(table, terms, gap):
    """Independently compile a multiset of event names. Keep only used registers."""
    if type(gap) is not int or gap not in (1, 2):
        raise ValueError("expected stride one or two")
    rules = []
    for name in terms:
        if name not in ALPHABET:
            raise ValueError("unknown extra count")
        when, _, test = name.partition(":")
        if test:
            register, value = test.split("=")
            rules.append((when, register, int(value)))
        else:
            rules.append((when, None, None))
    registers = tuple(r for r, _ in REGISTERS if any(k == r for _, k, _ in rules))
    todo = [(0,)*len(registers)]
    states = {todo[0]: 0}
    dest, pay, fees = [], [], []
    for flags in todo:
        m = dict(zip(registers, flags))
        active = [when for when, r, v in rules if m.get(r) == v]
        fees.append(active.count("end"))
        for b in range(2):
            update = dict(last=b, index=1-m.get("index", 0),
                          parity=m.get("parity", 0)^b, state=table[2*m.get("state", 0)+b][0])
            successor = tuple(update[r] for r in registers)
            if successor not in states:
                states[successor] = len(todo)
                todo.append(successor)
            dest.append(states[successor])
            pay.append(1+active.count(DIGITS[b]))
    return dict(next=dest, pay=pay, end=fees, gap=gap)


def find(rows):
    table = scanner.table(rows)
    samples = {g: differences(table, g) for g in (1, 2)}
    # Try growing words first. Reordering cannot alter the sample test.
    screen = {g: sorted(set(deltas), reverse=True) for g, deltas in samples.items()}
    screened = checked = 0
    for ids, gap in islice(proposals(), BUDGETS[-1]):
        if any(d[0]+sum(d[i+1] for i in ids) > 0 for d in screen[gap]):
            screened += 1
            continue
        terms = [ALPHABET[i] for i in ids]
        args = compile_price(table, terms, gap)
        checked += 1
        try:
            body = priced.produce(table, args, max_states=24)
        except ValueError as exc:
            if str(exc) not in ("positive price cycle on a path to completion",
                                "price rises on a complete word"):
                raise
            continue
        priced.check(table, args, body, max_states=24)
        return dict(rank=screened+checked, tried=screened+checked, checked=checked,
                    screened=screened, terms=terms, price=args, exclusions=[])
    exclusions = []
    for gap, deltas in samples.items():
        weights = separating_sum(deltas)
        if weights:
            exclusions.append(certificate(table, gap, weights))
    return dict(rank=0, tried=screened+checked, checked=checked, screened=screened,
                terms=[], price=None, exclusions=exclusions)


def separating_sum(deltas):
    """Find nonnegative row weights whose sum gains width and loses no event.

    Maximize weighted width gain at unit mass, with one nonnegative-gain
    constraint per event. Start at zero with slacks basic. Bland pivots use
    positive integer row scalings, including on the objective. Stop at any
    positive value. Only the returned weights matter to the checker.
    """
    n, m = len(deltas), len(deltas[0])
    # Constraints -event gain <= 0 and total mass <= 1. The last row is
    # objective - width gain = 0, with the objective variable implicit.
    raw = [[-v for v in col] for col in zip(*deltas)]
    matrix = raw[1:] + [[1]*n, raw[0]]
    for i, row in enumerate(matrix):
        row.extend(int(i == k) for k in range(m))
        row.append(int(i == m-1))
    basic = list(range(n, n+m))
    while matrix[-1][-1] == 0:
        entering = next((j for j, v in enumerate(matrix[-1][:-1]) if v < 0), None)
        if entering is None:
            return []
        leaving = None
        for i in range(m):
            a = matrix[i]
            if a[entering] <= 0:
                continue
            if leaving is not None:
                b = matrix[leaving]
                if (a[-1]*b[entering], basic[i]) >= (b[-1]*a[entering], basic[leaving]):
                    continue
            leaving = i
        if leaving is None:
            raise ArithmeticError("unit-mass program cannot be unbounded")
        pivot = matrix[leaving]
        basic[leaving] = entering
        for i, row in enumerate(matrix):
            if i == leaving or not row[entering]:
                continue
            new = [x*pivot[entering] - y*row[entering] for x, y in zip(row, pivot)]
            divisor = gcd(*new) or 1
            matrix[i] = [v//divisor for v in new]
    weights = {}
    factor = 1
    for j, row in zip(basic, matrix):
        if j < n and row[-1]:
            weights[j] = (row[-1], row[j])
            factor *= row[j]
    values = {j: num * (factor//den) for j, (num, den) in weights.items()}
    divisor = gcd(*values.values())
    return [[j, values[j]//divisor] for j in sorted(values)]


def certificate(table, gap, weights):
    """Check an obstruction with plain integer arithmetic, without trusting pivots."""
    if type(gap) is not int or gap not in (1, 2):
        raise ValueError("invalid exclusion stride")
    total = [0]*(len(ALPHABET)+1)
    for x, weight in weights:
        if type(x) is not int or not 0 <= x < 256 or type(weight) is not int or weight <= 0:
            raise ValueError("invalid input or multiplier")
        y = scanner.orbit(table, x, gap)[-1]
        for i, (before, after) in enumerate(zip(features(table, x), features(table, y))):
            total[i] += weight*(after-before)
    if total[0] <= 0 or min(total[1:]) < 0:
        raise ValueError("sum fails to defeat all nonnegative combinations")
    return dict(gap=gap, weights=weights, widthGain=total[0], termGains=total[1:])
