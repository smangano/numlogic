"""Bounded, target-blind proposal operators for D2.4 word invariants."""
from itertools import product
from random import Random

from . import d2journal, d24check, d24lang as lang

METHODS = ["enumerate", "random", "evolve", "guided"]
# Small primitive integer normals. One variable, pairs and triples all occur.
VECTORS = [v for v in product(range(-2, 3), repeat=3)
           if sum(map(abs, v)) <= 3 and 1 in map(abs, v)]
VISIBLE = [v for v in VECTORS if not v[2]]
AUX = [v for v in product((0, 1), (-1, 0, 1), (-1, 0, 1)) if v[1:] != (0, 0)]
BOUNDS = range(-2, 4)


def _cost(c):
    guard, a, b, h, m, d = c
    return abs(a)+abs(b)+abs(h)+abs(d)+m+(guard != -1)+2*(h != 0)


def _make(clauses, aux):
    cs = sorted(set(map(tuple, clauses)))
    return dict(clauses=[list(c) for c in cs],
                aux=list(aux) if any(c[3] for c in cs) else lang.ZERO[:])


def _ordered():
    """All syntactic conjunctions in increasing integer cost, then canonical order."""
    atoms = sorted([g, *v, m, d] for g in (-1, 0, 1) for v in VECTORS
                   for m in (0, 2, 3) for d in (range(m) if m else BOUNDS))
    atoms.sort(key=_cost)
    costs = list(map(_cost, atoms))

    def group(rest, start, chosen):
        if not rest:
            if any(c[3] for c in chosen):
                for aux in AUX:
                    yield _make(chosen, aux)
            else:
                yield _make(chosen, lang.ZERO)
            return
        if len(chosen) == lang.MAX_CLAUSES:
            return
        for j in range(start, len(atoms)):
            if costs[j] > rest:
                break
            yield from group(rest-costs[j], j+1, chosen+[atoms[j]])

    for cost in range(1, 1+lang.MAX_CLAUSES*max(costs)):
        yield from group(cost, 0, [])


def _atom(rng):
    vector = rng.choice(VECTORS if rng.randrange(3) == 0 else VISIBLE)
    guard = rng.choice([-1, -1, -1, 0, 1])
    m = rng.choice([0, 0, 0, 0, 2, 3])
    return [guard, *vector, m, rng.randrange(m) if m else rng.choice(BOUNDS)]


def fresh(rng):
    return _make([_atom(rng) for _ in range(rng.choice([1, 1, 1, 2, 2, 3]))],
                 rng.choice(AUX))


def _mutate(rng, parent):
    cs = [c[:] for c in parent["clauses"]]
    aux = parent["aux"]
    action = rng.randrange(7)
    if not cs or (action == 0 and len(cs) < lang.MAX_CLAUSES):
        cs.append(_atom(rng))
    elif action == 1 and len(cs) > 1:
        del cs[rng.randrange(len(cs))]
    elif action == 2 and aux != lang.ZERO:
        aux = rng.choice(AUX)
    else:
        clause, new = rng.choice(cs), _atom(rng)
        begin, end = rng.choice([(0, 1), (1, 4), (4, 6), (0, 6)])
        clause[begin:end] = new[begin:end]
    return _make(cs, aux if aux != lang.ZERO else rng.choice(AUX))


def _cross(rng, first, second):
    a, b = first["clauses"], second["clauses"]
    if not a or not b:
        return _mutate(rng, first if a else second)
    cs = [rng.choice(a), rng.choice(b)]
    if len(a)+len(b) > 2 and rng.randrange(2):
        cs.append(rng.choice(a+b))
    aux = rng.choice([p["aux"] for p in (first, second) if p["aux"] != lang.ZERO] or AUX)
    return _make(cs, aux)


def _value(weights, point):
    return sum(x*y for x, y in zip(weights, point[1:]))


def _repair(rng, task, row):
    """One edit, charged once. A failed implication permits two kinds of edit."""
    parent = row["candidate"]
    cs = [c[:] for c in parent["clauses"]]
    aux = parent["aux"]
    start = task["start"] + [0]
    step = row["step"]
    if step is None and row["status"] != "initial":
        return _mutate(rng, parent)
    if step is None or (step["after"][1] <= step["after"][2] and rng.randrange(2)):
        # Relax the first violated side condition at the start or successor.
        point = start if step is None else step["after"]
        for c in cs:
            if not lang.holds([c], point):
                x = _value(c[1:4], point)
                c[5] = x % c[4] if c[4] else max(min(BOUNDS), min(max(BOUNDS), x))
                return _make(cs, aux)
        return _mutate(rng, parent)
    # Try one projection separating the old source from the actual start.
    point = step["before"]
    weights = list(rng.choice(VISIBLE if aux == lang.ZERO else VECTORS))
    if _value(weights, point) > _value(weights, start):
        weights = [-x for x in weights]
    d = min(max(BOUNDS), max(min(BOUNDS), _value(weights, point)+1))
    guard = point[0] if point[0] != start[0] and rng.randrange(2) else -1
    addition = [guard, *weights, 0, d]
    if len(cs) == lang.MAX_CLAUSES:
        cs[rng.randrange(len(cs))] = addition
    else:
        cs.append(addition)
    return _make(cs, aux)


def _cell(p):
    cs = p["clauses"]
    return (len(cs), any(c[0] != -1 for c in cs), any(c[4] for c in cs),
            any(c[3] for c in cs))


def _rank(row):
    return (row["score"], -sum(map(_cost, row["candidate"]["clauses"])), -row["i"])


def _breed(rng, task, method, i, archive, rows, tournament=None):
    pool = [r for r in archive.values() if r["candidate"]["clauses"]]
    if not pool:
        return "fresh", [], fresh(rng)
    # Every injection survives long enough for one offspring, even when
    # it scored poorly or duplicated an earlier proposal.
    if i % 10 == 1:
        first = rows[-1]
    else:
        a, b = rng.choice(pool), rng.choice(pool)
        first = max(a, b, key=_rank) if tournament is None else tournament(i, a, b)
    a = first["candidate"]
    if i % 4 == 0 and len(pool) > 1:
        second = rng.choice([r for r in pool if r["i"] != first["i"]])
        return "cross", [first["i"], second["i"]], _cross(rng, a, second["candidate"])
    if method == "guided" and i % 3 == 0 and first["status"] in ("step", "initial"):
        return "repair", [first["i"]], _repair(rng, task, first)
    return "mutate", [first["i"]], _mutate(rng, a)


def search(task, method, seed, budget, oracle=d24check.solver_step, *, tournament=None):
    """Return the entire lineage. Each slot has an independent random stream."""
    archive, rows, seen = {}, [], set()
    ordered = _ordered()
    first = winner = None
    for i in range(1, budget+1):
        # Fresh genes are matched across stochastic arms, independent of
        # the amount of random work done on earlier proposals.
        rng = Random(int(d2journal.digest(["d24", seed, i]), 16))
        if i == 1:
            kind, parents, candidate = "direct", [], _make([], lang.ZERO)
        elif method == "enumerate":
            kind, parents, candidate = "enumerate", [], next(ordered)
        elif method == "random" or i <= 9 or i % 10 == 0:
            kind, parents, candidate = "fresh", [], fresh(rng)
        else:
            kind, parents, candidate = _breed(rng, task, method, i, archive, rows, tournament)
        key = d2journal.encode(candidate)
        if key in seen:
            result = dict(status="duplicate", step=None, stage="duplicate", score=0)
        else:
            result = d24check.assess(task, candidate, oracle)
            seen.add(key)
        row = dict(i=i, kind=kind, parents=parents, candidate=candidate, **result)
        rows.append(row)
        cell = _cell(candidate)
        if cell not in archive or _rank(row) > _rank(archive[cell]):
            archive[cell] = row
        if row["status"] == "proved":
            first, winner = i, candidate
            break
    return dict(task=task["name"], method=method, seed=seed, first=first, winner=winner,
                archive=sorted(r["i"] for r in archive.values()), log=rows)
