"""Construct two fixed, direction-disjoint D2.6 calibration panels."""
from functools import cache
from itertools import product
from random import Random

from . import d24lang as lang, d24search, d25bgen

# Each split has one old direction (a larger constant is essential for
# the reference) and four new directions. Include reflected coordinates.
TRAIN = ((1, 1), (1, 3), (3, 1), (3, 4), (4, 3))
TEST = ((2, 1), (1, 4), (4, 1), (2, 3), (3, 2))
PER_DIRECTION = 20


@cache
def _rows(a, b, d):
    """All sampled rows respect P=aL+bR >= d and G=R-L >= 0.

    L' = tL + jG + c,  G' = w(P-d) + zG + e.
    The coefficients of P-d, G, 1 in P'-d must all be nonnegative.
    """
    buckets = [[], [], []]
    for w, z, e in product(range(3), range(4), range(13)):
        for t in range(-b*w, 3):
            j0 = -((b*(z-t)) // (a+b))
            c0 = -(((t-1)*d + b*e) // (a+b))
            for j, c in product(range(j0, j0+2), range(c0, c0+2)):
                left = (t-j, j, c)
                right = (t-j+w*a-z, j+w*b+z, c+e-w*d)
                if max(map(abs, left+right)) <= 8:
                    buckets[0 if w == 0 else 1 if z == 0 else 2].append((left, right))
    return buckets


def _sample(rng, a, b):
    old = (a, b, 0) in d24search.VISIBLE
    d = rng.choice([i for i in range(-8, 9) if not old or i not in d24search.BOUNDS])
    gap = rng.randrange(13)
    l = (d - b*gap + a+b-1) // (a+b)
    start = [rng.randrange(2), l, l+gap]
    buckets = _rows(a, b, d)
    rows = []
    for _ in range(4):
        left, right = rng.choice(rng.choice([bucket for bucket in buckets if bucket]))
        rows.append([rng.randrange(2), list(left), list(right)])
    if rng.randrange(2):
        def mirror(f):
            return [f[1], f[0], -f[2]]
        start = [start[0], -start[2], -start[1]]
        rows = [[s, mirror(g), mirror(f)] for s, f, g in rows]
        a, b = -b, -a
    return start, rows, d24search._make([(-1, a, b, 0, 0, d)], lang.ZERO)


def generate(split, obstruction, progress=None):
    """Select on the base obstruction only. Never inspect an expansion policy."""
    side = ("A", "B").index(split)
    rng = Random(260100 + side)
    cases, seen = [], set()
    for a, b in (TRAIN, TEST)[side]:
        attempts = accepted = 0
        while accepted < PER_DIRECTION:
            attempts += 1
            if attempts > 50000:
                raise RuntimeError("panel quota unfilled")
            start, rows, reference = _sample(rng, a, b)
            if all(row[0] == start[0] for row in rows[2*start[0]:2*start[0]+2]):
                continue
            task = dict(name=f"{split}{len(cases)+1:03}", start=start, rows=rows)
            family = d25bgen.family(task)
            if int(family[-1], 16) % 2 != side or family in seen:
                continue
            cert = obstruction(task)
            if cert is None:
                continue
            seen.add(family)
            cases.append(dict(task=task, family=family, reference=reference, base=cert))
            accepted += 1
        if progress:
            progress(split, len(cases), "tables,", attempts, "draws for this direction")
    return cases
