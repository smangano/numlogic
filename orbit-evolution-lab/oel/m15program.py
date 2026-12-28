"""M15 producer. Bounded typed programs over anonymous word systems.

No reference measurements, expected verdicts, proof modules or evaluator
imports. The interpreter runs data, not arbitrary Python source.
"""
from dataclasses import dataclass
from itertools import product
from math import gcd
from random import Random

METHODS = ("evolution", "fresh_random", "directed_construction",
           "informed_deterministic")
FOLDS = ("first", "count", "last", "runs")
OPS = ("reverse", "invert", "left", "right", "next", "flip")
SOURCES = ("flat", "all", 0, 1)
# Compare streams by a fold of the differing cells, optionally subtract
# the result from the length of the aligned prefix.
METRICS = tuple(product(FOLDS, (False, True)))
CONTEXTS = (("none", 0),) + tuple(product(("both", "up", "down"), range(-2, 3)))


@dataclass(frozen=True)
class Plan:
    reader: tuple                 # reader or P lookup
    source: str | int             # case selection from P
    stride: int                   # -1 follows the chosen rule's phase change
    transforms: tuple             # composed edits on a periodic word
    metric: tuple                 # fold over a comparison
    domain: str                   # guard on prior tick result
    cap: int                      # proposed sublevel set
    period: int                   # 0 infers a period from the pattern
    context: tuple                # condition on a bit near the observed event

    def parts(self):
        return tuple(vars(self).values())


def random_reader(rng):
    if rng.randrange(6) == 0:
        return ("use", rng.choice(("gain", "motion")))
    m = rng.randint(1, 10)
    return (rng.choice(FOLDS), rng.randrange(2), m, rng.randrange(m), rng.randrange(2))


def fresh(rng):
    return Plan(random_reader(rng), rng.choice(SOURCES), rng.randint(-1, 5),
                tuple(rng.choice(OPS) for _ in range(rng.randrange(4))),
                rng.choice(METRICS), rng.choice(("flat", "all")), rng.randrange(4),
                rng.randrange(13), rng.choice(CONTEXTS))


def edit(a, b, rng):
    """Typed crossover, replacement, or insertion/deletion in a composition."""
    parts = list(a.parts())
    k = rng.randrange(5)
    if k == 0:
        parts = [rng.choice(pair) for pair in zip(parts, b.parts())]
    elif k == 1 and len(a.transforms) < 3:
        pos = rng.randrange(len(a.transforms) + 1)
        parts[3] = a.transforms[:pos] + (rng.choice(OPS),) + a.transforms[pos:]
    elif k == 2 and a.transforms:
        pos = rng.randrange(len(a.transforms))
        parts[3] = a.transforms[:pos] + a.transforms[pos+1:]
    else:
        other = fresh(rng)
        pos = rng.randrange(len(parts))
        parts[pos] = other.parts()[pos]
        if pos == 0 and len(a.reader) == 5 and rng.randrange(2):
            op, x, m, r, bit = a.reader
            parts[0] = rng.choice(((rng.choice(FOLDS), x, m, r, bit),
                                   (op, 1-x, m, r, bit), (op, x, m, r, 1-bit),
                                   (op, x, m, rng.randrange(m), bit)))
    return Plan(*parts)


def directed(pruned):
    """Enumerate trees by additive description cost, then declaration order."""
    readers = [(1, ("use", kind)) for kind in ("gain", "motion")]
    for m in range(1, 11):
        readers.extend((m.bit_length() + r.bit_length(), (op, a, m, r, bit))
                       for op, a, r, bit in product(FOLDS, range(2), range(m), range(2)))
    axes = [readers, [(0, x) for x in SOURCES],
            [(int(x >= 0), x) for x in range(-1, 6)],
            [(n, x) for n in range(4) for x in product(OPS, repeat=n)],
            [(0, x) for x in METRICS], [(0, x) for x in ("flat", "all")],
            [(x.bit_length(), x) for x in range(4)],
            [(x.bit_length(), x) for x in range(13)],
            [(int(op != "none") + abs(x), (op, x)) for op, x in CONTEXTS]]
    groups = []
    for axis in axes:
        levels = {}
        for cost, value in axis:
            levels.setdefault(cost, []).append(value)
        groups.append(sorted(levels.items()))

    def shapes(j, left, prefix):
        if j == len(groups):
            if not left:
                for reader in prefix[0]:
                    for source in prefix[1]:
                        for suffix in product(*prefix[2:]):
                            if (reader, source) in pruned:
                                break
                            yield (reader, source, *suffix)
            return
        for cost, values in groups[j]:
            if cost <= left:
                yield from shapes(j+1, left-cost, prefix+[values])

    for size in range(sum(g[-1][0] for g in groups)+1):
        for parts in shapes(0, size, []):
            yield Plan(*parts)


def informed():
    """Claude's hand-selected strategy. Infer the reader by trying cases.
    Try signed summaries with several sublevels, context bits and arms.
    """
    for m in range(1, 11):
        for a, r in product(range(2), range(m)):
            if m > 1 or a == 0:
                yield Plan(("first", a, m, r, 0), "flat", -1, (),
                           ("first", True), "flat", 1, 0, ("none", 0))
    for cap, context, period in product(range(4), CONTEXTS, range(13)):
        yield Plan(("use", "motion"), "flat", -1, (),
                   ("first", True), "flat", cap, period, context)


def choose(history, plan):
    """Read verified helper definitions and costs, by query at execution time."""
    reader, parents = plan.reader, []
    if reader[0] == "use":
        old = history.get(reader[1])
        if not old:
            return None, (), ()
        reader, record = old
        parents.append(record)
    rules = [n for n, (delta, _) in history["costs"].items()
             if plan.source == "all" or plan.source == n
             or (plan.source == "flat" and delta == 0)]
    return reader, rules, parents


def pattern(i, rule, stride, transforms):
    """Compose blocks until the initial phase repeats, then transform."""
    step, words = rule
    n = len(words)
    step = step if stride == -1 else stride
    if "next" in transforms:
        i += transforms.count("next")
    chunks = n // gcd(n, step)
    bits = [(words[(i+j*step) % n] >> k) & 1 for j in range(chunks) for k in range(5)]
    for op in transforms:
        if op == "reverse":
            bits.reverse()
        if op == "invert":
            bits = [1-x for x in bits]
        if op == "left":
            bits = bits[1:] + bits[:1]
        if op == "right":
            bits = bits[-1:] + bits[:-1]
        if op == "flip":
            bits = [x ^ (j % 2) for j, x in enumerate(bits)]
    return bits


def fold(op, mask, size):
    if op == "count":
        return mask.bit_count()
    if op == "first":
        return (mask & -mask).bit_length()-1 if mask else size
    if op == "last":
        return mask.bit_length()
    if op == "runs":
        return (mask & ~(mask >> 1)).bit_count()
    raise ValueError(op)


def measure(reader, i, u):
    op, a, m, r, bit = reader
    j = (r - a*i) % m
    if op == "first":
        if not bit:
            while (u >> j) & 1:
                j += m
            return j
        while j < u.bit_length():
            if (u >> j) & 1:
                return j
            j += m
        return None
    n = u.bit_length()
    cells = sum(1 << k for k in range(j, n, m))
    return fold(op, cells & (u if bit else ~u), n)


def distance(metric, word, reference, length):
    mask = (word ^ reference) & ((1 << length)-1)
    value = fold(metric[0], mask, length)
    return length-value if metric[1] else value


def potential(edges):
    """Least nonnegative upper price for the signed sample graph, or None."""
    prices = {x: 0 for u, v, _ in edges for x in (u, v)}
    for _ in range(len(prices)+1):
        changed = False
        for u, v, delta in edges:
            bound = prices[v]+delta
            if bound > prices[u]:
                prices[u] = bound
                changed = True
        if not changed:
            return prices
    return None  # positive cycle in this abstraction


def schedule(method, seed, pruned):
    """Yield (procedure, parent proposal numbers), resume with fitness."""
    if method in ("directed_construction", "informed_deterministic"):
        for item in (directed(pruned) if method == "directed_construction" else informed()):
            yield item, ()
        return
    rng = Random(731101+seed)
    pool = []
    serial = 0

    def select():
        return max(rng.sample(pool, 5), key=lambda x: x[0])

    while True:
        serial += 1
        if method == "fresh_random" or len(pool) < 64 or rng.randrange(8) == 0:
            item, parents = fresh(rng), ()
        else:
            _, a, x = select()
            _, b, y = select()
            item, parents = edit(a, b, rng), (x, y)
        score = yield item, parents
        if method == "evolution":
            pool.append((score, item, serial))
            if len(pool) > 64:
                pool.pop(0)
