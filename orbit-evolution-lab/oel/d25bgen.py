"""Generate affine word machines from coordinate bounds and finite lower tests."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from random import Random

from . import d2journal, d24lang, d24lean, d24search, d25, d25bmin

# All of these give an integer change of coordinates with g = R-L.
NORMALS = [(1, 0), (0, 1), (-1, 0), (0, -1), (-1, 2), (2, -1), (1, -2), (-2, 1)]


def _linear(rng, q, t, a, b, us, vs, gap_only):
    """Map P-u_s and g-v_s into the new coordinates by nonnegative rows."""
    # g' may use only g in the one-dimensional gap family.
    if gap_only:
        c, d, e, f = 0, rng.randint(1, 4), rng.randint(-2, 2), rng.randint(-2, 2)
    else:
        c, d = rng.choice([(1,0), (2,0), (0,1), (0,2), (1,1), (2,1), (1,2)])
        e, f = rng.randrange(3), rng.randrange(3)
    extra = rng.randrange(3) if gap_only else rng.choice([0,0,0,1,2])
    gap = [c*a-d, c*b+d, vs[t]+extra-c*us[q]-d*vs[q]]
    p = [e*a-f, e*b+f, us[t]+rng.choice([0,0,1,2])-e*us[q]-f*vs[q]]
    left = [(x-b*y)*(a+b) for x, y in zip(p, gap)]
    return [t, left, [x+y for x, y in zip(left, gap)]]


def _thresholds(rng, k):
    # Choose whether a threshold belongs to both states or varies by state.
    a, b = rng.choice(NORMALS)
    u = rng.randint(-2, 2)
    v = rng.randint(1, 3)
    us, vs = [u]*2, [v]*2
    gap_only = False
    if k == 1:
        gap_only = bool(rng.randrange(2))
        if not gap_only:
            vs = [0, 0]
    elif k == 2:
        style = rng.randrange(3)
        if style == 1:
            vs, us = [0, 0], rng.sample(range(-2, 4), 2)
        elif style == 2:
            gap_only, vs = True, rng.sample(range(1, 4), 2)
    elif rng.randrange(2):
        us = rng.sample(range(-2, 4), 2)
    else:
        vs = rng.sample(range(1, 4), 2)
    clauses = []
    for x, y, levels in [(a, b, None if gap_only else us), (-1, 1, vs)]:
        # Only the gap has a built-in lower bound of zero. P >= 0 is an
        # additional clause even when both state thresholds are zero.
        if levels is None or ((x, y) == (-1, 1) and levels == [0, 0]):
            continue
        if levels[0] == levels[1]:
            clauses.append([-1, x, y, 0, 0, levels[0]])
        else:
            clauses.extend([[s, x, y, 0, 0, levels[s]] for s in (0, 1)])
    g = vs[0]+rng.randrange(2)
    left = (us[0]+rng.randrange(2)-b*g)*(a+b)
    rows = [_linear(rng, q, t, a, b, us, vs, gap_only) for q, t in _edges(rng)]
    return [0, left, left+g], rows, d24search._make(clauses, d24lang.ZERO)


def _edges(rng):
    # Require both states reachable and an edge back.
    return [(s, t) for s in (0, 1) for t in rng.choice([(0,1), (1,0), (1-s,1-s)])]


def _helper(rng, k):
    """Plant L >= 2+H and R >= 3-H, with g >= 1 if k=3."""
    z, o = rng.sample([-1, 0], 2)
    width = k-2
    rows = []
    for i, (_, t) in enumerate(_edges(rng)):
        h = (z, o)[i % 2]
        # Both S=L+R-5 and T=R-L-width are nonnegative. Use
        # L'=2+h+a*S+b*T and R'=3-h+c*S+d*T, with c>=a, d>=b.
        c, d = rng.choice([(2,0), (0,3), (0,4), (1,2), (2,1), (0,0)])
        a, b = rng.randint(0, c), rng.randint(0, d)
        rows.append([t, [a-b, a+b, 2+h-5*a-width*b],
                     [c-d, c+d, 3-h-5*c-width*d]])
    cs = [[-1, 1, 0, -1, 0, 2], [-1, 0, 1, 1, 0, 3]]
    if width:
        cs.append([-1, -1, 1, 0, 0, 1])
    return [0, 2, 3], rows, d24search._make(cs, [0,z,o])


def draw(rng, k, helper):
    start, rows, ref = _helper(rng, k) if helper else _thresholds(rng, k)
    if any(abs(n) > 8 for _, f, g in rows for n in f+g):
        return None
    task = dict(name="pending", start=start, rows=rows)
    d24lang.validate_task(task)
    d24lang.validate_candidate(ref)
    return task, ref


def family(task):
    """Ignore constants and relabellings. Collapse autonomous gap dynamics."""
    rows = task["rows"]
    gap = all(sum(f[:2]) == sum(g[:2]) for _, f, g in rows)

    def key(flip, reflect):
        groups = [[], []]
        for i, (t, f, g) in enumerate(rows):
            slopes = f[:2]+g[:2]
            if gap:
                slopes = [g[1]-f[1]]
            elif reflect:
                slopes.reverse()
            groups[(i//2)^flip].append([t^flip, *slopes])
        return [sorted(group) for group in groups]
    return d2journal.digest(min(key(f, r) for f in (0,1) for r in (0,1)))


def check_reference(ref, size):
    """Check membership in the narrow search grammar, beyond type checking."""
    d24lang.validate_candidate(ref)
    if (tuple(ref["aux"]) not in [*d24search.AUX, (0,0,0)]
            or len(ref["clauses"]) != size
            or ref != d24search._make(ref["clauses"], ref["aux"])):
        raise ValueError("reference size or helper outside search grammar")
    for _, a, b, c, m, d in ref["clauses"]:
        if ((a,b,c) not in d24search.VECTORS or m not in (0,2,3)
                or (not m and d not in d24search.BOUNDS)
                or (c and ref["aux"] == d24lang.ZERO)):
            raise ValueError("clause outside generator grammar")


def validate(plan):
    if (type(plan) is not dict or set(plan) != {"format","seed","attempt_limit","quotas",
            "methods","budget","training_replicas","test_replicas"}
            or plan["format"] != "oel.d25b.plan.v1" or plan["methods"] != d25.METHODS
            or type(plan["quotas"]) is not list or not 1 <= len(plan["quotas"]) <= 5
            or any(type(plan[x]) is not int or not 1 <= plan[x] <= limit for x, limit in
                   (("seed",2**32-1),("attempt_limit",30000),("budget",80),
                    ("training_replicas",3),("test_replicas",2)))):
        raise ValueError("invalid D2.5b plan")
    seen = set()
    for q in plan["quotas"]:
        if (type(q) is not dict or set(q) != {"size","helper","train","test"}
                or type(q["size"]) is not int or q["size"] not in (1,2,3)
                or type(q["helper"]) is not bool or q["helper"] and q["size"] == 1
                or (q["size"],q["helper"]) in seen
                or any(type(q[x]) is not int or not 1 <= q[x] <= limit
                       for x, limit in (("train",600),("test",120)))):
            raise ValueError("invalid generation quota")
        seen.add((q["size"],q["helper"]))


def generate(plan, progress=None):
    validate(plan)
    cases, stats, tables = [], [], set()
    for quota in plan["quotas"]:
        k, helper = quota["size"], quota["helper"]
        rng = Random(int(d2journal.digest(["D25b", plan["seed"], k, helper]), 16))
        counts = Counter()
        for _ in range(plan["attempt_limit"]):
            item = draw(rng, k, helper)
            if item is None:
                counts["range"] += 1
                continue
            task, ref = item
            group = family(task)
            split = "test" if int(group, 16) % 6 == 0 else "train"
            key = d2journal.encode(task["rows"])
            if counts[split] == quota[split] or key in tables:
                counts["full_or_repeat"] += 1
                continue
            check_reference(ref, k)
            lower = d25bmin.certify(task, k)
            if lower is None:
                counts["inconclusive"] += 1
                continue
            tables.add(key)
            task["name"] = f"M{len(cases)+1:04d}"
            cases.append(dict(task=task, split=split, size=k, family=group, reference=ref,
                              lower=lower, failure=d25bmin.bad_states(task)[0]))
            counts[split] += 1
            if all(counts[s] == quota[s] for s in ("train", "test")):
                break
        else:
            raise ValueError(f"unfilled size {k}, helper {helper} quota: {counts}")
        stats.append(dict(counts))
        if progress:
            progress(k, helper, dict(counts))
    return dict(format="oel.d25b.corpus.v1", plan=plan, stats=stats, cases=cases)


def prove(jobs, workers=1, progress=None):
    """Limit parallelism. Each group gets an independent, single-threaded Lean workspace."""
    if type(workers) is not int or not 1 <= workers <= 4:
        raise ValueError("expected one to four Lean workers")
    batches = [jobs[j:j+8] for j in range(0, len(jobs), 8)]
    def checked(part):
        try:
            if d24lean.replay(part, with_grind=True)[1] != ["proved"]*len(part):
                raise ValueError("expected positive D2.5b proof certificates")
            return len(part)
        except (ValueError, RuntimeError) as err:
            raise RuntimeError(f"failed batch starting {part[0][0]['name']}: {err}") from err
    n = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for count in pool.map(checked, batches):
            n += count
            if progress and (n % 128 == 0 or n == len(jobs)):
                progress("Lean", n, len(jobs))
    return n


def references(corpus):
    return [(c["task"], {"candidate": c["reference"]}) for c in corpus["cases"]]


def verify(plan, corpus, *, replay=False, workers=1, progress=None):
    expected = generate(plan, progress)
    if d2journal.encode(expected) != d2journal.encode(corpus):
        raise ValueError("generated machine or minimum evidence changed")
    return prove(references(expected), workers, progress) if replay else 0
