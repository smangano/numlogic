"""Learn an ordered list of ways to propose new halfspaces from a table.

The learner receives tables alone. A recipe forms v_i + k v_j from register
projections and transition slopes. The table supplies the constant through
its first 31 prefixes. Proposed inequalities are conjectures until verified.
"""
from itertools import product
from math import gcd
from random import Random

from . import d2journal, d24lang as lang, d24search, d25bmin

SLOTS = 4
MAX_RULES = 16
POLICIES = ("learned", "random", "ordered", "tight_random", "tight_ordered",
            "threshold", "preimage")
DIRECTIONS = tuple((a, b) for a, b in product(range(-4, 5), repeat=2) if gcd(a, b) == 1)
OLD = frozenset((a, b) for a, b, _ in d24search.VISIBLE)
RECIPES = tuple([(i, 0, 0) for i in range(10)] +
                [(i, j, k) for i, j in product(range(10), repeat=2) if i != j
                 for k in (-2, -1, 1, 2) if k != 1 or i < j])


def _features(task):
    return [(1, 0), (0, 1)] + [tuple(f[:2]) for _, l, r in task["rows"] for f in (l, r)]


def direction(features, recipe):
    i, j, k = recipe
    a, b = (x+k*y for x, y in zip(features[i], features[j]))
    divisor = gcd(a, b)
    return (a//divisor, b//divisor) if divisor else None


def _pools(task):
    points = d25bmin._prefixes(task, lang.ZERO)
    full, tight, wider = [], {}, []
    for a, b in DIRECTIONS:
        upper = min(8, min(a*l+b*r for _, l, r, _ in points))
        old = (a, b) in OLD
        for d in range(upper, -9, -1):
            if old and d in d24search.BOUNDS:
                continue
            atom = (-1, a, b, 0, 0, d)
            full.append(atom)
            if d == upper:
                tight[a, b] = atom
            if old:
                wider.append(atom)
    return full, tight, wider


def sufficient(task, atom):
    """Cheap training signal. Check continuous inductiveness of one extra cut.

    For P=aL+bR and G=R-L, write each required affine expression
    uL+vR+w as m(P-d) + nG + c. All coefficients must be nonnegative.
    Decline parallel cuts. This test need not recognize every integer proof.
    """
    _, a, b, _, _, d = atom
    _, l, r = task["start"]
    if a+b == 0 or l > r or a*l+b*r < d:
        return False
    sign = 1 if a+b > 0 else -1
    for _, f, g in task["rows"]:
        for x, y, offset in ((-1, 1, 0), (a, b, d)):
            u, v, w = (x*i+y*j for i, j in zip(f, g))
            m = sign*(u+v)
            if (m < 0 or abs(a+b)*v < b*m or abs(a+b)*(w-offset) + d*m < 0):
                return False
    return True


def learn(tasks):
    """Greedy set cover. Each table has only four slots even during training."""
    offers, hits = [], []
    for task in tasks:
        features = _features(task)
        tight = _pools(task)[1]
        offers.append([tight.get(direction(features, r)) for r in RECIPES])
        hits.append({atom for atom in tight.values() if sufficient(task, atom)})
    selected, covered = [], set()
    used = [set() for _ in tasks]
    for _ in range(MAX_RULES):
        def score(j):
            i, k, scale = RECIPES[j]
            wins = [t for t, row in enumerate(offers) if row[j] in hits[t]]
            gains = sum(t not in covered and len(used[t]) < SLOTS for t in wins)
            return (-gains, -len(wins), abs(scale), i, k, scale)
        best = min(range(len(RECIPES)), key=score)
        gain, support = (-n for n in score(best)[:2])
        if not gain:
            break
        for t, row in enumerate(offers):
            atom = row[best]
            if atom is not None and len(used[t]) < SLOTS:
                used[t].add(atom)
                if atom in hits[t]:
                    covered.add(t)
        selected.append(dict(recipe=list(RECIPES[best]), hits=support, gain=gain,
                             covered=len(covered)))
    return selected


def propose(task, policy, library):
    """Return exactly four distinct, prefix-compatible additions. No solver calls."""
    if policy not in POLICIES:
        raise ValueError("unknown generator policy")
    full, tight, wider = _pools(task)
    features = _features(task)
    rng = Random(d2journal.digest(["D26", policy, task["start"], task["rows"]]))
    added = {}

    def offer(atom, source):
        if atom is not None and len(added) < SLOTS:
            added.setdefault(atom, source)

    def size(atom):
        return d24search._cost(atom), atom

    if policy == "learned":
        for index, rule in enumerate(library, 1):
            offer(tight.get(direction(features, rule["recipe"])), f"rule {index}")
    elif policy == "preimage":
        for j in range(2, 10, 2):
            offer(tight.get(direction(features, (j+1, j, -1))), policy)
    else:
        if policy == "threshold":
            # Strongest admissible wider bound per old direction first.
            candidates = sorted(wider, key=lambda c: (c[1:3], -c[-1]))
            first = {}
            for c in candidates:
                first.setdefault(c[1:3], c)
            candidates = sorted(first.values(), key=lambda c: (c not in tight.values(), size(c)))
            candidates += sorted(wider, key=size)
        else:
            candidates = list(tight.values()) if policy.startswith("tight_") else full
            if policy.endswith("random"):
                rng.shuffle(candidates)
            else:
                candidates.sort(key=size)
        for atom in candidates:
            if len(added) == SLOTS:
                break
            offer(atom, policy)
    for pool in (tight.values(), full):
        if len(added) == SLOTS:
            break
        for atom in sorted(pool, key=size):
            offer(atom, "fallback")
    if len(added) != SLOTS or (policy == "threshold" and "fallback" in added.values()):
        raise ValueError("too few eligible conditions for the matched budget")
    return [dict(atom=list(a), source=s) for a, s in added.items()]
