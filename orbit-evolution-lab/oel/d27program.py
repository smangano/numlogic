"""D2.7 measurement programs on canonical low-first words.

The arithmetic is a nonnegative sum of observations and a positive multiple
of width. The compiler, rather than the search, constructs the priced reader.
"""
from collections import Counter

from . import priced, scanner

OPS = ("count", "end", "ever", "parity")
MEMORY = 6
PRODUCT = 4*MEMORY
MAX = 10**6


def clock(rows):
    """Choose a stride by the most frequent first return period. Ties go short."""
    table = scanner.table(rows)
    periods = Counter()
    for seed in range(64):
        seen = {}
        for t, x in enumerate(scanner.orbit(table, seed, 32)):
            if x in seen:
                periods[t-seen[x]] += 1
                break
            seen[x] = t
    gap = min(periods, key=lambda g: (-periods[g], g)) if periods else 1
    return dict(periods={str(p): n for p, n in sorted(periods.items())},
                missing=64-sum(periods.values()), gap=gap)


def canonical(transitions):
    """Number reachable memory labels by first use and drop unused labels."""
    ids, queue, result = {0: 0}, [0], []
    for q in queue:
        for target in transitions[2*q:2*q+2]:
            if target not in ids:
                ids[target] = len(ids)
                queue.append(target)
            result.append(ids[target])
    return tuple(result)


def validate(program):
    if type(program) is not dict or set(program) != {"width", "next", "terms"}:
        raise ValueError("expected width, next and terms")
    f = program["next"]
    if (type(f) is not list or not 2 <= len(f) <= 2*MEMORY or len(f) % 2
            or any(type(q) is not int or not 0 <= q < len(f)//2 for q in f)
            or canonical(f) != tuple(f)):
        raise ValueError("noncanonical finite memory")
    if type(program["width"]) is not int or not 1 <= program["width"] <= MAX:
        raise ValueError("a positive width coefficient is required")
    terms = program["terms"]
    if type(terms) is not list or len(terms) > 3*MEMORY+2:
        raise ValueError("invalid term list")
    keys = []
    for row in terms:
        if type(row) is not dict or set(row) != {"op", "index", "coefficient"}:
            raise ValueError("malformed observation")
        op, i, c = row["op"], row["index"], row["coefficient"]
        if (op not in OPS or type(i) is not int or not 0 <= i < (len(f)//2 if op == "end" else len(f))
                or type(c) is not int or not 1 <= c <= MAX):
            raise ValueError("invalid observation")
        keys.append((OPS.index(op), i))
    if (sorted(set(keys)) != keys or any(sum(t["op"] == op for t in terms) > 1
                                         for op in ("ever", "parity"))):
        raise ValueError("repeat or disorder in observation list")


def measure(program, x):
    """Reference semantics independent of the streaming compiler."""
    validate(program)
    if type(x) is not int or x < 0:
        raise ValueError("expected a nonnegative input")
    state, visits = 0, Counter()
    for j in range(x.bit_length()):
        step = 2*state + ((x >> j) & 1)
        visits[step] += 1
        state = program["next"][step]
    value = program["width"]*x.bit_length()
    for row in program["terms"]:
        i = row["index"]
        obs = dict(count=visits[i], end=int(state == i), ever=int(visits[i] > 0),
                   parity=visits[i] % 2)
        value += row["coefficient"]*obs[row["op"]]
    return value


def compile_measure(program, gap):
    """Extend the observer only by the Boolean registers actually used."""
    validate(program)
    terms = {(t["op"], t["index"]): t["coefficient"] for t in program["terms"]}
    todo = [(0, False, False)]
    index = {todo[0]: 0}
    nxt, pay, end = [], [], []
    for q, hit, odd in todo:
        end.append(terms.get(("end", q), 0) +
                   sum(v for (op, _), v in terms.items()
                       if (op == "ever" and hit) or (op == "parity" and odd)))
        for b in range(2):
            k = 2*q+b
            dest = (program["next"][k], hit or ("ever", k) in terms, odd ^ (("parity", k) in terms))
            if dest not in index:
                index[dest] = len(todo)
                todo.append(dest)
            nxt.append(index[dest])
            pay.append(program["width"] + terms.get(("count", k), 0))
    args = dict(next=nxt, pay=pay, end=end, gap=gap)
    priced.validate(args, max_states=PRODUCT)
    return args
