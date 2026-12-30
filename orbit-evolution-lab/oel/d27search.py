"""D2.7 proposal engine. Inputs are six scanner rows and a policy name.

Only the fitter imports SciPy. No proof files, reference machines, verifier
tables, machine identifiers or previously fitted coefficients are inputs.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import chain
from math import lcm
from random import Random

from . import d27program as lang, priced, scanner
from .rank_search import shapes

POLICIES = ("guided", "random", "ordered")
BUDGET = 144261
BATCH = 128
KEEP = 32
SEED = 270001


def _fresh(rng):
    n = rng.randrange(1, lang.MEMORY+1)
    # Conditional on reachability, each rooted transition graph of size n
    # has the same number of labellings. Draw again if it has unused states.
    while True:
        f = lang.canonical([rng.randrange(n) for _ in range(2*n)])
        if len(f) == 2*n:
            return f


def _breed(rng, parents, lineage=None):
    parent = rng.choice(parents)
    f = list(parent)
    if lineage is not None:
        lineage.append(parent)
    n = len(f)//2
    if rng.randrange(2):
        mate = rng.choice(parents)
        if lineage is not None:
            lineage.append(mate)
        for i in range(min(len(f), len(mate))):
            if mate[i] < n and rng.randrange(4) == 0:
                f[i] = mate[i]
    if n < lang.MEMORY and rng.randrange(4) == 0:
        q = rng.randrange(n)
        f.extend(f[2*q:2*q+2])
        f[rng.randrange(2*n)] = n
        n += 1
    for _ in range(1+rng.randrange(3)):
        f[rng.randrange(len(f))] = rng.randrange(n)
    return lang.canonical(f)


def _population(method, observe=None):
    """Send back integer fitness tuples. One proposal per distinct memory."""
    if method == "ordered":
        for f in chain.from_iterable(shapes(n) for n in range(1, lang.MEMORY+1)):
            yield f
        return
    rng = Random(SEED)
    seen, elite = set(), []
    while True:
        group = []
        parents = [f for score, f in elite]
        for i in range(BATCH):
            for trial in range(16):
                lineage = [] if observe else None
                # Keep a quarter of each generation for fresh draws. Also
                # replenish if a local neighbourhood is already exhausted.
                if not parents or i % 4 == 0 or trial >= 8:
                    f = _fresh(rng)
                else:
                    f = _breed(rng, parents, lineage)
                if f not in seen:
                    break
            else:
                continue
            seen.add(f)
            if observe:
                observe(f, lineage)
            score = yield f
            group.append((score, f))
        if method == "guided":
            # Let distinct scores occupy the first slots; a single long
            # plateau otherwise takes over the parent list immediately.
            merged = sorted(elite+group)
            fronts = {}
            for score, f in merged:
                fronts.setdefault(score, f)
            elite = list(fronts.items())[:KEEP]
            elite += [item for item in merged if item not in elite][:KEEP-len(elite)]


def _observations(f, pairs):
    """Changes in event counts, end tests, seen flags and parity flags."""
    cache = {}
    def observe(x):
        if x not in cache:
            q, counts = 0, [0]*len(f)
            for j in range(x.bit_length()):
                event = 2*q+((x >> j) & 1)
                counts[event] += 1
                q = f[event]
            terminal = [0]*(len(f)//2)
            terminal[q] = 1
            cache[x] = (counts + terminal + [int(v > 0) for v in counts] +
                        [v % 2 for v in counts])
        return cache[x]
    return [(y.bit_length()-x.bit_length(),
             tuple(b-a for a, b in zip(observe(x), observe(y)))) for x, y in pairs]


def _columns(f, differences):
    """For each Boolean operator choose the trigger with largest aggregate
    decrease on examples where raw width grew. Ties prefer early events."""
    k = len(f)
    i = k+k//2
    rises = [v for d, v in differences if d > 0]
    def trigger(start):
        return min(range(k), key=lambda j: sum(v[start+j] for v in rises))
    return list(range(i)) + [i+trigger(i), i+k+trigger(i+k)]


def _project(differences, columns):
    return [(d, tuple(v[i] for i in columns)) for d, v in differences]


def _score(changes):
    # A width increase without a declining sensor is impossible to repair
    # with nonnegative coefficients. More independent options are preferable.
    downs = [sum(x < 0 for x in v) for d, v in changes if d > 0]
    conflicts = sum(n == 0 for n in downs)
    return conflicts, sum(n == 1 for n in downs), -sum(downs)


def _fit(changes, stats):
    """Positive width fixes scale. Minimize the sum of extra coefficients."""
    from scipy.optimize import linprog
    if not changes:
        raise ValueError("no sample transitions to fit")
    constraints = sorted(set(changes))
    stats["fit_calls"] += 1
    result = linprog([1]*len(changes[0][1]), A_ub=[v for d, v in constraints],
                     b_ub=[-d for d, v in constraints], bounds=(0, None),
                     method="highs")
    if result.status == 2:
        stats["no_fit"] += 1
        return None
    if not result.success:
        raise RuntimeError(f"fit failed: {result.message}")
    return result.x


def _program(f, columns, fit):
    rationals = [Fraction(float(v)).limit_denominator(10000) for v in fit]
    width = lcm(*(r.denominator for r in rationals))
    k = len(f)
    sensors = [(op, i) for op in lang.OPS for i in range(k//2 if op == "end" else k)]
    terms = [dict(op=sensors[j][0], index=sensors[j][1], coefficient=int(width*r))
             for j, r in zip(columns, rationals) if r]
    return dict(next=list(f), width=width, terms=terms)


def search(rows, method, *, progress=None, budget=BUDGET, observe=None):
    if method not in POLICIES or type(budget) is not int or not 1 <= budget <= BUDGET:
        raise ValueError("invalid policy or budget")
    table = scanner.table(rows)
    gap = lang.clock(rows)["gap"]
    if gap not in (1, 2):
        raise ValueError("observed stride outside the available proof checker")
    pairs = [(x, scanner.orbit(table, x, gap)[-1]) for x in range(512)]
    train = [(x, y) for x, y in pairs if x != y]
    small = [(x, y) for x, y in train if x < 64]
    if not small:
        raise ValueError("empty calibration sample")
    stream = _population(method, observe)
    digest = sha256()
    stats = dict(screened=0, fit_calls=0, no_fit=0, unsupported=0)
    submitted, score, winner = 0, None, None
    checkpoints = []
    for attempts in range(1, budget+1):
        f = stream.send(score)
        # A fixed-length prefix makes graph boundaries unambiguous.
        digest.update(bytes([len(f), *f]))
        if attempts > 1 and (attempts-1) % 10000 == 0:
            checkpoints.append(dict(attempts=attempts-1, submitted=submitted, **stats))
            if progress:
                progress(method, attempts-1, stats)
        data = _observations(f, small)
        columns = _columns(f, data)
        changes = _project(data, columns)
        score = (2, *_score(changes))
        if score[1]:
            stats["screened"] += 1
            continue
        if _fit(changes, stats) is None:
            continue
        full = _project(_observations(f, train), columns)
        score = (1, *_score(full))
        if score[1]:
            stats["screened"] += 1
            continue
        fit = _fit(full, stats)
        if fit is None:
            continue
        score = (0, *score[1:])
        program = _program(f, columns, fit)
        args = lang.compile_measure(program, gap)
        submitted += 1
        try:
            body = priced.produce(table, args, max_states=lang.PRODUCT)
        except ValueError:
            stats["unsupported"] += 1
            continue
        priced.check(table, args, body, max_states=lang.PRODUCT)
        winner = dict(program=program, args=args, body=body)
        break
    return dict(method=method, attempts=attempts, submitted=submitted, stats=stats,
                checkpoints=checkpoints, stream=digest.hexdigest(),
                status="proved" if winner else "exhausted", winner=winner)
