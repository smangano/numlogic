"""Local D2.22d search. Only data from the selected public rows enters replay."""
from collections import defaultdict
from functools import lru_cache
from random import Random
from fractions import Fraction
from math import lcm
from . import scanner
from .d222d import DEPTH, readers, dominates, tally, verify_cover, tasks, trace

# Published depth-32 exits from Claude's independent PR #167 review.
EXITS = {
    5022: 22639832003407777420950313907788060329232,
    13814: 3 << 30,
    13820: 1 << 29,
    28935: 42169973260551276469510633326624,
    40338: 1 << 30,
    40554: 1 << 30,
}


def starts(code):
    seeds = dict.fromkeys([EXITS[code], *range(1024)])
    random = Random(2224)
    for n in (*range(10, 65), 80, 96, 128, 160, 192, 224, 248):
        for a in (1, 3, 5, 7, 9, 15, 31):
            for b in (-1, 0, 1):
                seeds[(a << n)+b] = None
        for _ in range(16):
            seeds[random.getrandbits(n)] = None
    if len(seeds) > 16384 or max(seeds).bit_length() > 256:
        raise ValueError("input limit exceeded")
    return list(seeds)


def paths(table, seeds):
    """One prefix and its distinct continuation, stopping at any repetition."""
    for x in seeds:
        v = [x]
        seen = {x}
        for _ in range(128):
            y = scanner.tick(table, v[-1])
            if y in seen:
                break
            v.append(y)
            seen.add(y)
        if len(v) > DEPTH:
            yield tuple(v)


def pool(paths):
    """Try small late width records first. Keep a deterministic range of widths."""
    by_size = defaultdict(list)
    for v in paths:
        base = max(v[:DEPTH]).bit_length()
        t = max(range(DEPTH, len(v)), key=lambda i: v[i].bit_length())
        gain = v[t].bit_length()-base
        if gain > 0:
            by_size[base//8].append((-gain, t, v[0], v))
    result = {}
    for key, group in sorted(by_size.items()):
        for _, t, x, v in sorted(group)[:32]:
            result[x, t] = (*v[:DEPTH], v[t])
    return list(result.items())


def cover(dest, pool):
    """Extract a closed subgraph of the greatest set with a dominator for each premise."""
    scored = lru_cache(None)(lambda x: tally(dest, x))
    rows = []
    for j, (_, v) in enumerate(pool):
        y = scored(v[-1])
        initial = tuple(scored(x) for x in v[:-1])
        if all(dominates(y, x) for x in initial):
            return [j], [[[[0, 1]] for _ in initial]]
        rows.append((initial, y))
    candidates = list(range(len(rows)))
    while candidates:
        by_end = defaultdict(list)
        for j in candidates:
            by_end[rows[j][1][-1]].append(j)
        choices = {}
        for j in candidates:
            links = []
            for x in rows[j][0]:
                k = next((k for k in by_end[x[-1]] if dominates(rows[k][1], x)), None)
                if k is None:
                    break
                links.append(k)
            else:
                choices[j] = links
        if len(choices) == len(candidates):
            # Reachable subgraph from the first row is still closed.
            names = {candidates[0]: 0}
            order = [candidates[0]]
            for j in order:
                for k in choices[j]:
                    if k not in names:
                        names[k] = len(order)
                        order.append(k)
            return order, [[[[names[k], 1]] for k in choices[j]] for j in order]
        candidates = list(choices)
    return [], []


def search(code, rows):
    table = scanner.table(rows)
    seeds = starts(code)
    traj = list(paths(table, seeds))
    points = pool(traj)[:48]
    result = []
    for dest in readers():
        ix, links = cover(dest, points)
        samples = [list(points[j][0]) for j in ix]
        if ix:
            verify_cover(dest, [points[j][1] for j in ix], links)
            status, candidate = 'cover', None
        else:
            status, samples, candidate = fit(dest, traj)
        result.append(dict(next=list(dest), status=status,
                           samples=samples, links=links, candidate=candidate))
    return dict(code=code, rows=rows, width=[EXITS[code], 32], readers=result, starts=len(seeds))


def violation(words, dest, charge, fee, local=False):
    """Find an explicit contradiction to the first-eight maximum consequence."""
    @lru_cache(maxsize=32768)
    def price(x):
        value = q = 0
        while x:
            k = 2*q + (x & 1)
            value += charge[k]
            q = dest[k]
            x >>= 1
        return value + fee[q]

    for path in words:
        if local:
            prices = list(map(price, path[:DEPTH]))
            for i in range(DEPTH, len(path)):
                y = price(path[i])
                if y > max(prices) and path[i-DEPTH].bit_length() <= 256:
                    yield path[i-DEPTH], DEPTH, path[i-DEPTH:i+1]
                    break
                prices[i % DEPTH] = y
            continue
        start = max(map(price, path[:DEPTH]))
        for i in range(DEPTH, len(path)):
            if price(path[i]) > start:
                yield path[0], i, (*path[:DEPTH], path[i])
                break


def fit(dest, paths, limit=128, initial=(), local=False):
    """Find a small inconsistent set over the reals, or keep the finite fit."""
    import z3
    solver = z3.SolverFor('QF_LRA')
    solver.set(timeout=30000)
    cost = [z3.Real('c%d' % i) for i in range(len(dest))]
    end = [z3.Real('e%d' % i) for i in range(len(dest)//2)]
    solver.add(*[c >= 1 for c in cost], *[e >= 0 for e in end])

    @lru_cache(None)
    def price(x):
        *counts, q = tally(dest, x)
        return z3.Sum([end[q], *[a*w for a, w in zip(counts, cost) if a]])

    pay = [1]*len(dest)
    fee = [0]*len(end)
    samples = []
    for i in range(limit):
        fail = initial[i] if i < len(initial) else next(violation(paths, dest, pay, fee, local), None)
        if fail is None:
            return 'open', samples, dict(pay=pay, end=fee)
        x, t, v = fail
        goal = price(v[-1])
        constraint = z3.Or([goal <= price(u) for u in v[:-1]])
        solver.assert_and_track(constraint, 's%d' % len(samples))
        samples.append([x, t])
        if i+1 < len(initial):
            continue
        status = solver.check()
        if status == z3.unsat:
            core = {int(str(k)[1:]) for k in solver.unsat_core()}
            return 'unsat', [s for j, s in enumerate(samples) if j in core], None
        if status != z3.sat:
            break
        model = solver.model()
        values = [Fraction(model[v].numerator_as_long(), model[v].denominator_as_long())
                  for v in cost+end]
        scale = lcm(*(x.denominator for x in values))
        weights = [int(x*scale) for x in values]
        pay, fee = weights[:len(dest)], weights[len(dest):]
    return 'open', samples, None


def structured(table, existing, budget=4096):
    """Complete low prefixes to depth-eight width records.

    Use the previously verified D2.22c construction only to *choose seeds*.
    Search the finite graph backwards from states where the final iterate
    alone fails its width test. Complete arbitrary prefixes by shortest exits.
    """
    from .d222ccolumns import advance, signature
    prefixes = []
    for x in range(1 << DEPTH):
        state = ()
        for i in range(DEPTH):
            state = advance(table, state, (x >> i) & 1, True)
        prefixes.append(state)
    todo = list(dict.fromkeys(prefixes))
    seen = set(todo)
    edge, incoming = {}, defaultdict(list)
    memo, finish = [{}, {}, {}], {}
    first = sum(1 << (3*j) for j in range(DEPTH+1))
    for state in todo:
        if signature(table, state, memo) & first == 1 << (3*DEPTH):
            finish[state] = (0, 0)
        edge[state] = []
        for b in (0, 1):
            out = advance(table, state, b, False)
            edge[state].append(out)
            if out not in seen:
                seen.add(out)
                todo.append(out)
            incoming[out].append((state, b))
    back = list(finish)
    for state in back:
        end, length = finish[state]
        for prev, b in incoming[state]:
            if prev not in finish:
                finish[prev] = (2*end+b, length+1)
                back.append(prev)
    start = [x for x, s in enumerate(prefixes) if s in finish]
    rand = Random(2238)
    seen = set(existing)
    if not start:
        return
    for j in range(4*budget):
        x = start[j] if j < len(start) else rand.choice(start)
        state, i = prefixes[x], DEPTH
        count = 0 if j < len(start) else rand.randrange(1, 65)
        for _ in range(count):
            choices = [b for b in (0, 1) if edge[state][b] in finish]
            if not choices:
                break
            b = rand.choice(choices)
            state = edge[state][b]
            x |= b << i
            i += 1
        x |= finish[state][0] << i
        if x not in seen and x.bit_length() <= 256:
            yield x
            seen.add(x)
            if len(seen) >= len(existing)+budget:
                break


def shifted(table, existing):
    """A rebound after an early peak may be visible only with a later start."""
    seen = set(existing)
    more = []
    for v in paths(table, existing):
        for i in range(1, len(v)-DEPTH):
            x = v[i]
            if x not in seen and x.bit_length() <= 256:
                more.append(x)
                seen.add(x)
                if len(more) >= 3900:
                    return more
    return more


def patterned(existing, budget=4608):
    """Reserve the last starts for runs, repeated motifs and sparse defects."""
    rng = Random(8222)
    seen = set(existing)
    for low in range(12):
        for gap in range(6):
            for high in range(1, 7):
                for reps in (1, 4, 11, 28):
                    word = '1'*low+'0'+('1'*gap+'0')*reps+'1'*high
                    x = int(word[::-1], 2)
                    if x not in seen:
                        seen.add(x)
                        yield x
                        if len(seen) >= len(existing)+budget:
                            return
    while len(seen) < len(existing)+budget:
        n = rng.randrange(19, 257)
        k = rng.randrange(2, 23)
        motif = rng.getrandbits(k)
        x = (motif * ((1 << (k*(n//k+1)))-1)//((1 << k)-1)) % (1 << n)
        for _ in range(rng.randrange(7)):
            x ^= 1 << rng.randrange(n)
        if x not in seen:
            seen.add(x)
            yield x


def cyclic_path(table, x):
    """Up to 128 ticks. Append up to eight cycle values after reaching a loop
    so every wraparound window is represented.
    """
    v = [x]
    seen = {x}
    for _ in range(128):
        y = scanner.tick(table, v[-1])
        if y in seen:
            cycle = v[v.index(y):]
            v += (cycle*DEPTH)[:min(DEPTH,129-len(v))]
            break
        v.append(y)
        seen.add(y)
    return tuple(v)


def bank(code, table):
    seeds = starts(code)
    seeds += list(structured(table, seeds))
    seeds += shifted(table, seeds)
    seeds += list(patterned(seeds))
    return seeds


def control(table, dest, m, direct):
    """Simpler rules on any shape left by the joint rejection."""
    import z3
    n = len(dest)
    w = [z3.Real(chr(97+i)) for i in range(n+n//2)]
    solver = z3.SolverFor('QF_LRA')
    solver.set(timeout=30000)
    solver.add([s >= int(i < n) for i, s in enumerate(w)])
    traces = [scanner.orbit(table, x, m) for x in range(1024)]
    k = 1 if direct else m

    def dot(x, weights):
        *cs, q = tally(dest, x)
        return weights[n+q]+sum(a*b for a, b in zip(cs, weights))

    @lru_cache(None)
    def symbolic(x):
        *cs, q = tally(dest, x)
        return z3.Sum([w[n+q], *[a*b for a, b in zip(cs, w) if a]])

    fees = [1]*n+[0]*(n//2)
    for _ in range(128):
        bad = next((v for v in traces if dot(v[m], fees) >
                    max(dot(x, fees) for x in v[:k])), None)
        if bad is None:
            break
        solver.assert_and_track(z3.Or([symbolic(bad[m]) <= symbolic(x)
                                       for x in bad[:k]]), 's%d' % bad[0])
        status = solver.check()
        if status == z3.unsat:
            core = sorted(int(str(x)[1:]) for x in solver.unsat_core())
            return dict(m=m, direct=direct, xs=core)
        if status != z3.sat:
            break
        model = solver.model()
        fees = [Fraction(str(model[v])) for v in w]
    # No loss of candidate information in the archived run. A different
    # platform that leaves a control open must report that explicitly.
    return dict(m=m, direct=direct, status='open')


def pending(case):
    return [r for r in case['readers'] if r['status'] == 'open' and r['candidate']]


def extend(case, table, seeds, step):
    """Carry counterexamples and the remaining refinement count across stages."""
    if not pending(case):
        return
    if step == 'slide':
        traj = [cyclic_path(table, x) for x in seeds]
    else:
        extra = list(structured(table, seeds)) if step == 'record' else shifted(table, seeds)
        if len(seeds)+len(extra) > 16384:
            raise ValueError('too many starting values')
        traj = list(paths(table, extra)) + list(paths(table, seeds))
        seeds.extend(extra)
        case['starts'] = len(seeds)
    for r in pending(case):
        prev = [(x, t, trace(table, (x, t))) for x, t in r['samples']]
        status, samples, candidate = fit(tuple(r['next']), traj, initial=prev, local=step == 'slide')
        r.update(status=status, samples=samples, candidate=candidate)


def experiment(code, rows):
    from . import d222dbits, d222dgraph
    table = scanner.table(rows)
    case = search(code, rows)
    seeds = starts(code)
    case['survivors'] = []
    for step in ('initial', 'record', 'shift', 'slide'):
        if step != 'initial':
            extend(case, table, seeds, step)
        case['survivors'].append(sum(r['status'] == 'open' for r in case['readers']))
    if not pending(case):
        return case
    extra = list(patterned(seeds))
    if len(seeds)+len(extra) > 16384:
        raise ValueError('too many starting values')
    case['starts'] += len(extra)
    trials = list(paths(table, extra))
    for r in pending(case):
        dest = tuple(r['next'])
        args = dest, r['candidate']['pay'], r['candidate']['end']
        r['controls'] = [control(table, dest, m, direct)
                         for direct in (True, False) for m in range(1, DEPTH+int(direct))]
        outcome, count, bad = d222dgraph.prefix_test(table, *args)
        r['graph'] = dict(status=outcome, labels=count)
        status, hit = d222dbits.challenge(table, *args, 28)
        r['circuit'] = dict(status=status, bits=28, milliseconds=30000)
        example = bad or next(violation(trials, *args, local=True), None)
        if example or hit is not None:
            # A refuted model is not a refutation of the transition table.
            r['refuted'] = example[0] if example else hit
            r['candidate'] = None
    return case


def run():
    """Fresh run, with a wall-clock cap. Never overwrite a checked report."""
    import signal
    try:
        import z3
    except ImportError as exc:
        raise RuntimeError("fresh searches require the z3 Python bindings") from exc

    def stop(*_):
        raise TimeoutError("D2.22d search budget expired")

    old = signal.signal(signal.SIGALRM, stop)
    signal.alarm(3600)
    try:
        return dict(depth=DEPTH, cases=[experiment(c, rows) for c, rows in tasks().items()])
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)
