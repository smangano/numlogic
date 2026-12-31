"""D2.22d: public task boundary and exact, solver-independent witness replay."""
from hashlib import sha256
import json
from . import d222tasks, scanner

CODES = (5022, 13814, 13820, 28935, 40338, 40554)
DEPTH = 8
HERE = d222tasks.D2 / 'd222d'


def tasks():
    result = {t['code']: t['rows'] for t in d222tasks.check()['tasks'] if t['code'] in CODES}
    if tuple(result) != CODES:
        raise ValueError("missing or reordered public table")
    return result


def readers():
    """Canonical BFS names. A fresh state always has the next unused name."""
    def grow(prefix, seen):
        if len(prefix) == 2*seen:
            if seen == size:
                yield prefix
            return
        for q in range(min(size, seen+1)):
            yield from grow(prefix+(q,), max(seen, q+1))
    for size in range(1, 4):
        yield from grow((), 1)


def tally(dest, x):
    """Digit-edge counts and the state receiving the terminal fee."""
    q, uses = 0, [0]*len(dest)
    while x:
        k = 2*q + (x & 1)
        uses[k] += 1
        q = dest[k]
        x >>= 1
    return (*uses, q)


def dominates(y, x):
    return (y[-1] == x[-1] and sum(y) > sum(x)
            and all(a >= b for a, b in zip(y, x)))


def trace(table, pair):
    x, t = pair
    if (type(x) is not int or x < 0 or x.bit_length() > 256
            or type(t) is not int or not DEPTH <= t <= 128):
        raise ValueError("out-of-bounds trajectory")
    v = scanner.orbit(table, x, t)
    return (*v[:DEPTH], v[-1])


def verify_cover(dest, words, links):
    """For each earlier word, compare to an average of final endpoints."""
    if not words or len(links) != len(words):
        raise ValueError("empty or unmatched collective witness")
    ends = [tally(dest, v[-1]) for v in words]
    for block, row in zip(words, links):
        if len(row) != DEPTH:
            raise ValueError("incomplete initial block")
        for value, mix in zip(block, row):
            counts = tally(dest, value)
            excess = [0]*len(dest)
            for j, a in mix:
                if (type(j) is not int or not 0 <= j < len(words) or type(a) is not int
                        or a < 1 or ends[j][-1] != counts[-1]):
                    raise ValueError("invalid link or terminal state")
                for k in range(len(dest)):
                    excess[k] += a*(ends[j][k]-counts[k])
            if min(excess) < 0 or max(excess) == 0:
                raise ValueError("weighted edge counts do not strictly dominate")


PIN = 'bed3ab751386c5177f213698d0308cd1824fb5e0cee5bee2df582a0096312aff'


def price(r, x):
    a = r['candidate']
    *edges, q = tally(r['next'], x)
    return a['end'][q] + sum(w*k for k, w in zip(edges, a['pay'], strict=True))


def check_fit(r, words):
    p = r['candidate']
    if (not p or len(p['pay']) != len(r['next']) or len(p['end'])*2 != len(r['next'])
            or any(type(w) is not int or w < 1 for w in p['pay'])
            or any(type(w) is not int or w < 0 for w in p['end'])):
        raise ValueError("missing or malformed finite fit")
    for v in words:
        if price(r, v[-1]) > max(price(r, x) for x in v[:-1]):
            raise ValueError("refuted fit")
    if ([(c['direct'], c['m']) for c in r['controls']] !=
            [(b, m) for b in (True, False) for m in range(1, DEPTH+int(b))]):
        raise ValueError("missing comparison")
    if (r['graph'] != dict(status='label limit', labels=131072)
            or r['circuit'] != dict(status='unknown', bits=28, milliseconds=30000)):
        raise ValueError("unexpected search termination")


def check():
    raw = (HERE / 'report.json').read_bytes()
    if sha256(raw).hexdigest() != PIN:
        raise ValueError("D2.22d evidence differs from the frozen report")
    report = json.loads(raw)
    if (report['depth'] != DEPTH or tuple(c['code'] for c in report['cases']) != CODES):
        raise ValueError("wrong comparison")
    shapes = list(readers())
    for c, rows in zip(report['cases'], tasks().values(), strict=True):
        if (c['rows'] != rows or not 0 < c['starts'] <= 16384
                or [tuple(r['next']) for r in c['readers']] != shapes):
            raise ValueError("wrong scanner, sample budget or reader set")
        table = scanner.table(rows)
        width = [x.bit_length() for x in trace(table, c['width'])]
        if max(DEPTH, *width[:-1]) >= width[-1]:
            raise ValueError("invalid width witness")
        saved = {}

        def orbit(x, t):
            if (x, t) not in saved:
                saved[x, t] = trace(table, (x, t))
            return saved[x, t]

        for r in c['readers']:
            words = [orbit(*s) for s in r['samples']]
            if not 1 <= len(words) <= 128:
                raise ValueError("unexpected evidence length")
            if r['status'] == 'cover':
                verify_cover(r['next'], words, r['links'])
            elif r['status'] == 'open':
                check_fit(r, words)
            elif r['status'] != 'unsat':
                raise ValueError("unknown reader status")
            if r['status'] != 'open' and r['candidate'] is not None:
                raise ValueError("residual price on a rejected reader")
        if c['survivors'][-1] != sum(r['status'] == 'open' for r in c['readers']):
            raise ValueError("unmatched survivor count")
    return report


def summary(report):
    yield "Machine  Readers   Count cover   SMT exclusion   Open at 8"
    for c in report['cases']:
        states = [r['status'] for r in c['readers']]
        yield (f"{c['code']:7} {len(states):8} {states.count('cover'):13}"
               f" {states.count('unsat'):15} {states.count('open'):11}")
    yield "Saved results. Open means a finite fit only. Use --audit for solver and orbit replay."


def audit(report):
    from . import d222dsmt, d222dfind
    total = controls = windows = 0
    for c in report['cases']:
        table = scanner.table(c['rows'])
        total += d222dsmt.verify(c['rows'], [r for r in c['readers'] if r['status'] == 'unsat'])
        survivors = [r for r in c['readers'] if r['status'] == 'open']
        if not survivors:
            continue
        for r in survivors:
            for ctl in r['controls']:
                m = ctl['m']
                test = dict(next=r['next'], samples=[(x, m) for x in ctl['xs']])
                controls += d222dsmt.verify(c['rows'], [test], m=m, direct=ctl['direct'])
        seeds = d222dfind.bank(c['code'], table)
        if len(set(seeds)) != c['starts'] or max(seeds).bit_length() > 256:
            raise ValueError("unexpected start set")
        for x in seeds:
            values = d222dfind.cyclic_path(table, x)
            for r in survivors:
                costs = [price(r, y) for y in values]
                for i in range(DEPTH, len(costs)):
                    if costs[i] > max(costs[i-DEPTH:i]):
                        raise ValueError(f"counterexample on {c['code']} at {values[i-DEPTH]}")
                    windows += 1
    return total, controls, windows
