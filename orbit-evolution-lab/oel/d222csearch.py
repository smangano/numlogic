"""D2.22c. The experiment gets six rows. Selection sees only Boolean masks."""
from hashlib import sha256

from . import d222ccolumns as col, d222clearn, scanner

DEPTH = 32
BUDGET = 1024
SEEDS = (222, 223)


def order(m, seed):
    """Fixed shuffle independent of table, counterexamples and target."""
    return sorted(range(3*m), key=lambda j: sha256(f"{seed}/{j}".encode()).digest())


def select(table, m, seed, memory):
    columns = order(m, seed)
    def shuffle(row):
        return sum(((row >> j) & 1) << i for i, j in enumerate(columns))
    rows = []
    for x, n in memory:
        if n >= m:
            v = col.comparisons(table, x, n, m)
            rows.append((shuffle(v), shuffle(v >> 3)))
    answer = d222clearn.choose(len(columns), columns.index(0), rows)
    if answer is None:
        return None
    return sum(1 << j for i, j in enumerate(columns) if answer >> i & 1)


def terms(mask):
    return [list(divmod(i, 3)) for i in range(mask.bit_length()) if mask >> i & 1]


def fail(table, layer, before, after):
    example = layer.counterexample(before, after)
    if example is not None:
        x, n = example
        marks = col.comparisons(table, x, n, layer.depth)
        if n < layer.depth or marks & before or not marks & after:
            raise ArithmeticError("invalid implication counterexample")
    return example


def record(seed):
    return dict(seed=seed, status="exhausted", depth=0, states=0, trials=0,
                trace=[], solution=[], deletions=[], equivalent=None, **{"return": None})


def trial(result, layer, mask, example):
    x, n = example if example is not None else (-1, -1)
    result["trials"] += 1
    result["trace"].append(dict(m=layer.depth, terms=terms(mask), x=x, n=n))
    if example is None:
        result.update(solution=terms(mask), status="closed")


def learn(table, seed, cache):
    """Teacher loop. Cache finite automata only, never samples across runs."""
    result, memory = record(seed), []
    for depth in range(1, DEPTH+1):
        result["depth"] = depth
        while True:
            if result["trials"] >= BUDGET:
                result["status"] = "limit"
                return result
            mask = select(table, depth, seed, memory)
            if mask is None:
                break
            layer = cache(depth)
            if layer is None:
                result.update(status="limit", states=col.LIMIT)
                return result
            result["states"] = max(result["states"], layer.count)
            counter = fail(table, layer, mask, mask << 3)
            trial(result, layer, mask, counter)
            if counter is None:
                return result
            if counter in memory:
                raise ArithmeticError("repeated counterexample")
            memory.append(counter)
    return result


def direct(table, cache):
    """Separate positive control. It gets the rule, including the search order."""
    result = record(0)
    for depth in range(1, DEPTH+1):
        result["depth"] = depth
        layer = cache(depth)
        if layer is None:
            result.update(status="limit", states=col.LIMIT)
            break
        result["states"] = max(result["states"], layer.count)
        counter = fail(table, layer, 1, 1 << (3*depth))
        trial(result, layer, sum(1 << (3*i) for i in range(depth)), counter)
        if counter is None:
            break
    return result


def audit_solution(table, layer, result):
    """Post-hoc only. Check semantic equivalence and individual deletions."""
    mask = sum(1 << (3*i+d) for i, d in result["solution"])
    m = layer.depth
    full = sum(1 << (3*i) for i in range(m))
    result["equivalent"] = all(bool(row & mask) == bool(row & full) for row in layer.signatures)
    result["return"] = fail(table, layer, 1, 1 << (3*m)) is None
    if fail(table, layer, mask, mask << 3) is not None:
        raise ArithmeticError("invalid solution")
    for i, d in result["solution"]:
        if i == 0:
            continue
        reduced = mask ^ (1 << (3*i+d))
        x, n = fail(table, layer, reduced, reduced << 3) or (-1, -1)
        result["deletions"].append(dict(i=i, x=x, n=n))


def experiment(rows):
    table = scanner.table(rows)
    layers = col.layers(table, DEPTH)
    saved = []
    def cache(depth):
        while len(saved) < depth:
            try:
                saved.append(next(layers))
            except (StopIteration, col.Limit):
                return None
        return saved[depth-1]
    learned = [learn(table, seed, cache) for seed in SEEDS]
    runs = [*learned, direct(table, cache)]
    for result in runs:
        if result["solution"]:
            audit_solution(table, cache(result["depth"]), result)
    return dict(runs=runs, counts=[s.count for s in saved],
                patterns=[len(s.signatures) for s in saved])
