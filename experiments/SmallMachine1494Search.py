"""Three cycle-guided experiments. See notes/1494-cycle-search.md.

'fit' never imports the holdout. After freezing a fit, run 'test' on the JSON.
The search and its random control use NumPy. All ranks and prices use integers.
"""
import argparse
import json
import random
import re
from collections import defaultdict
from pathlib import Path

import numpy as np

from SmallMachine1494CyclePrices import SEEDS, rank
from SmallMachine1494Pairs import scan
from SmallMachine1494Prices import LOGS

SEED = 0xCC431E79725BE3
SLOTS, POP, GEN = 5, 64, 64
MINIMUM = 16


def tick(x):
    return scan(0, x) >> 1


def rows(x, n):
    for _ in range(n):
        yield x
        x = tick(x)


def train_cycles():
    for p, x in re.findall(r"period (\d+) candidate (0x[0-9a-f]+)", SEEDS.read_text()):
        if int(x, 16):
            yield int(p), int(x, 16)


def rings(seeds):
    for p, x in seeds:
        ring = list(rows(x, p))
        assert len(set(ring)) == p and tick(ring[-1]) == x
        yield ring


def moves(x, k):
    w = x.bit_length()
    code = 0
    for _ in range(k):
        x = tick(x)
        v = x.bit_length()
        code = 2 * code + int(v > w)
        w = v
    return code


def cycle_tables(cycles, k):
    """Solve R(u)-R(v) = width(y)-width(x) on cyclic observations.

    Every connected component leaves one free additive constant. Normalize
    to minimum zero on each component. An inconsistency means no such table.
    """
    adj = defaultdict(list)
    for ring in cycles:
        for x, y in zip(ring, ring[1:] + ring[:1]):
            a, b = moves(x, k), moves(y, k)
            step = x.bit_length() - y.bit_length()
            adj[a].append((b, step))
            adj[b].append((a, -step))
    table, count = {}, 0
    for a in adj:
        if a in table:
            continue
        part, todo = {a: 0}, [a]
        count += 1
        while todo:
            v = todo.pop()
            for w, d in adj[v]:
                target = part[v] + d
                if w in part and part[w] != target:
                    return len(adj), None, None
                if w not in part:
                    part[w] = target
                    todo.append(w)
        low = min(part.values())
        table.update({w: h - low for w, h in part.items()})
    return len(adj), count, table


def differences(a, b):
    return [x-y for x, y in zip(a, b, strict=True)]


def observations(x):
    """Successive lists share all preceding features, including the constant."""
    s = bin(x)[2:]
    bits = [1, len(s), s.count('1'), len(s) - len(s.rstrip('0'))]
    yield bits
    for k in range(2, 5):
        bits = bits + [sum(s[i:i+k] == format(v, f'0{k}b') for i in range(len(s)-k+1))
                       for v in range(1 << k)]
        yield bits
    path = [y.bit_length() for y in rows(x, 19)]
    for t in (4, 8, 12, 18):
        yield bits + path[1:t+1]


def cycle_study(cycles):
    # Rank on observed values removes identically zero and redundant features.
    words = [x for ring in cycles for x in ring]
    library = {x: list(observations(x)) for x in words}
    dims = {}
    for i, name in enumerate(('basic', 'pairs', 'triples', 'quadruples',
                              '+4 ticks', '+8 ticks', '+12 ticks', '+18 ticks')):
        values = [library[x][i] for x in words]
        diff = [differences(library[x][i], library[tick(x)][i]) for x in words]
        r, d = rank(values), rank(diff)
        dims[name] = [len(values[0]), r, d, r-d]
    stats = {}
    for k in range(1, 19):
        n, c, table = cycle_tables(cycles, k)
        stats[k] = [n, c]
        if table is not None:
            assert all(len({x.bit_length()+table[moves(x, k)] for x in ring}) == 1
                       for ring in cycles)
    first = min(k for k in stats if stats[k][1])
    return {'ranks': dims, 'moves': stats, 'first': first}


def obligations(paths, key):
    """Count ordered pairs on each supplied path with a later wider row."""
    total = misses = 0
    example = None
    for path in paths:
        earlier = []
        for y in path:
            b = key(y)
            for x, a in earlier:
                if y.bit_length() > x.bit_length():
                    total += 1
                    if a == b:
                        misses += 1
                        if example is None:
                            example = [x, y]
            earlier.append((y, b))
    return [misses, total, example]


def distinctions(cycles, k):
    # One lap plus all wraps, count each cyclic ordered pair exactly once.
    paths = [ring[i:] + ring[:i] for ring in cycles for i in range(len(ring))]
    # On each rotated cycle only compare the start to each following point.
    tests = {'ones': int.bit_count, 'top12': lambda x: (x << 12) >> x.bit_length(),
             'low12': lambda x: x % 4096,
             'ends12': lambda x: ((x << 12) >> x.bit_length(), x % 4096)}
    for h in sorted({k, 8, 16, 32, 64, 127, 128}):
        tests[f'move{h}'] = lambda x, h=h: moves(x, h)
    pairs = [(p[0], y) for p in paths for y in p[1:] if y.bit_length() > p[0].bit_length()]
    climb = list(rows(SEED, 146))
    result = {}
    for name, key in tests.items():
        memo = {x: key(x) for r in cycles for x in r}
        misses, total, example = obligations([climb], key)
        missed = [(x, y) for x, y in pairs if memo[x] == memo[y]]
        result[name] = [len(missed), len(pairs), misses, total, example or next(iter(missed), None)]
    return result


class Orbits:
    """Exact first visit to the widest future row, by recurrence and suffix maxima."""
    def __init__(self):
        self.data = {0: (0, 0)}
        self.owner = {0: 0}

    def add(self, x):
        path = {}
        while x not in self.data and x not in path:
            if len(path) >= 200000:
                raise RuntimeError("recurrence guard reached, no label inferred")
            path[x] = len(path)
            x = tick(x)
        trace = list(path)
        if x in path:
            loop = trace[path[x]:]
            trace = trace[:path[x]]
            peak = max(y.bit_length() for y in loop)
            for i, y in enumerate(loop):
                steps = next(j for j in range(len(loop))
                             if loop[(i+j) % len(loop)].bit_length() == peak)
                self.data[y] = (peak, steps)
                self.owner[y] = min(loop)
        peak, steps = self.data[x]
        for y in reversed(trace):
            steps += 1
            if y.bit_length() >= peak:
                peak, steps = y.bit_length(), 0
            self.data[y] = (peak, steps)
            self.owner[y] = self.owner[x]


def sample(rng, widths, count):
    return [rng.getrandbits(w-1) | (1 << (w-1)) for w in widths for _ in range(count)]


def training():
    cycles = list(rings(train_cycles()))
    oracle = Orbits()
    for ring in cycles:
        oracle.add(ring[0])
    allowed = set(oracle.owner.values())
    seeds = [int(line.split()[9], 16) for line in (LOGS/'qwidth-1494.log').read_text().splitlines()
             if 'witness 0x' in line]
    assert SEED in seeds and len(seeds) == 58
    for x in seeds + sample(random.Random(1494), (32, 64, 128), 16):
        oracle.add(x)
    # Never train on rows of, or paths into, a cycle outside the 18 plus zero.
    train = sorted(x for x in oracle.data if x and oracle.owner[x] in allowed)
    assert all(tick(x) == 0 or oracle.owner[tick(x)] in allowed for x in train)
    assert SEED in train
    return cycles, oracle, train


# Evolve H, the number of ticks inspected by P(x) = peak width through H(x).
# A term is coefficient * feature, or coefficient * feature * Boolean gate.
# A gate compares two primitive observations or tests a single feature.
COEFF = (-32, -16, -8, -4, -2, -1, 1, 2, 4, 8, 16, 32)


def primitives(x, table, k):
    s = bin(x)[2:]
    w = len(s)
    first = s[0]
    a = s.count('1')
    changes = (x ^ (x >> 1)).bit_count() - 1
    path = list(rows(x, MINIMUM + 1))
    heights = [y.bit_length()-w for y in path]
    code = 0
    for i in range(k):
        code = 2*code + int(heights[i+1] > heights[i])
    return {
        'one': 1, 'width': w, 'ones': a, 'zeros': w-a, 'changes': changes,
        'topRun': w-len(s.lstrip(first)), 'lowRun': w-len(s.rstrip(s[-1])),
        'top4': (x << 4) >> w, 'low4': x % 16, 'imbalance': abs(w-2*a),
        'bandOnes': ((x >> max(0, w-74)) & ((1 << max(0, min(13, w-61)))-1)).bit_count(),
        'odd': x % 2, 'sawCyclePattern': int(code in table), 'cycleFee': table.get(code, 0),
        'gain1': heights[1], 'gain4': heights[4], 'gain8': heights[8],
        'gain16': heights[16], 'peak8': max(heights[:9]), 'peak16': max(heights),
        'valley16': min(heights), 'time16': heights.index(max(heights)),
        'lastPeak16': 16 - heights[::-1].index(max(heights)),
        'fall16': max(heights)-heights[16],
        'span16': max(heights)-min(heights),
        'nextOnesDelta': path[1].bit_count()-a,
        'longestZeros': max(map(len, s.split('1'))),
        'longestOnes': max(map(len, s.split('0'))),
    }


class Matrix:
    def __init__(self, domain, oracle, k, table):
        self.domain = domain
        self.need = np.array([oracle.data[x][1] for x in domain], dtype=np.int64)
        columns = defaultdict(list)
        for x in domain:
            for name, value in primitives(x, table, k).items():
                columns[name].append(value)
        self.data = {key: np.array(vals, dtype=np.int64) for key, vals in columns.items()}
        self.names = tuple(self.data)

    def expression(self, terms):
        values = np.zeros_like(self.need)
        for c, a, u, v in terms:
            add = c * self.data[a]
            if u:
                add *= (self.data[u] > self.data[v])
            values += add
        return values

    def fit(self, terms):
        values = self.expression(terms)
        # Solve for the smallest intercept satisfying every observed peak.
        # At and below the 16-tick floor, the constraint is automatic.
        b = int(np.max(self.need-values, where=self.need > MINIMUM, initial=-10**12))
        work = int(np.maximum(MINIMUM, b + values).sum())
        return (work, len(terms), sum(bool(u) for _, _, u, _ in terms), b, terms)

    def apply(self, formula):
        return np.maximum(MINIMUM, self.expression(formula['terms']) + formula['bias'])


def program(result, size):
    work, _, _, b, terms = result
    return {'bias': b, 'terms': terms, 'mean_ticks': round(work/size, 4)}


def search(matrix, seed, evolution):
    rng = random.Random(seed)

    def feature():
        return rng.choice(matrix.names)

    def term():
        u, v = (feature(), feature()) if rng.random() < 0.65 else ('', '')
        return rng.choice(COEFF), feature(), u, v

    def fresh():
        return tuple(sorted(term() for _ in range(rng.randint(1, 5))))

    def child(pool):
        a = list(rng.choice(pool))
        op = rng.randrange(6)
        i = rng.randrange(len(a))
        c, f, u, v = a[i]
        if op == 0:  # recombine terms from two parents
            other = rng.choice(pool)
            a = a[:i] + list(other[rng.randrange(len(other)):])
        elif op == 1:
            a[i] = rng.choice(COEFF), f, u, v
        elif op == 2:
            a[i] = c, feature(), u, v
        elif op == 3:
            a[i] = c, f, feature(), feature()
        elif op == 4 and len(a) > 1:
            a.pop(i)
        elif len(a) < 5:
            a.append(term())
        else:
            a[i] = term()
        return tuple(sorted(a[:5]))

    winners, seen, curve = [], set(), []
    for _ in range(GEN):
        pool = [r[-1] for r in winners]
        population = []
        while len(population) < POP:
            g = child(pool) if evolution and pool and rng.random() < 0.85 else fresh()
            if g not in seen:
                seen.add(g)
                population.append(matrix.fit(g))
        winners = sorted(winners + population)[:12]
        curve.append(winners[0][0])
    assert len(seen) == POP * GEN
    return program(winners[0], len(matrix.domain)), curve


def fit():
    cycles, oracle, train = training()
    study = cycle_study(cycles)
    k = study['first']
    assert k <= MINIMUM
    table = cycle_tables(cycles, k)[2]
    data = Matrix(train, oracle, k, table)
    models = {'constant': program(data.fit(()), len(train)),
              'width': program(min(data.fit(((i, 'width', '', ''),)) for i in range(17)), len(train))}
    curves = {}
    for i in range(SLOTS):
        for name in ('random', 'evolved'):
            tag = name + str(i)
            models[tag], curves[tag] = search(data, 149400+i, name == 'evolved')
            assert np.all(data.apply(models[tag]) >= data.need)
            print(tag, models[tag]['mean_ticks'], flush=True)
    return {'training_rows': len(train), 'study': study, 'distinctions': distinctions(cycles, k),
            'formulas': models, 'curves': curves,
            'selected': {g: min((tag for tag in models if tag.startswith(g)),
                                key=lambda tag: (models[tag]['mean_ticks'], tag))
                         for g in ('random', 'evolved')}}


def evaluate(frozen):
    from SmallMachine1494Holdout import seeds
    cycles, oracle, train = training()
    trainset = set(train)
    k = frozen['study']['first']
    table = cycle_tables(cycles, k)[2]
    hidden = list(rings(seeds()))
    blind = {x for ring in hidden for x in ring}
    assert len(blind) == 861 and not blind.intersection(trainset)
    rng = random.Random(149499)
    wide = sample(rng, (40, 80, 160, 320), 48)
    panels = {'cycles': blind,
              'small': set(range(1, 65536)),
              'wide': {x for root in wide for x in rows(root, 32)},
              'powers': {(1 << n)+d for n in range(17, 257) for d in (-1, 0, 1)}}
    taken = trainset.copy()
    results = {}
    for label, original in panels.items():
        group = sorted(original - taken - {0})
        taken.update(group)
        for x in group:
            oracle.add(x)
        data = Matrix(group, oracle, k, table)
        summary = {}
        for tag, formula in frozen['formulas'].items():
            horizons = data.apply(formula)
            misses = np.flatnonzero(horizons < data.need)
            bad = None
            if len(misses):
                j = int(misses[0])
                x, h = group[j], int(horizons[j])
                peak, when = oracle.data[x]
                seen = max(y.bit_length() for y in rows(x, h+1))
                assert seen < peak
                bad = [x, h, seen, when, peak]
            summary[tag] = {'mean_ticks': round(float(horizons.mean()), 4),
                            'missed': len(misses), 'witness': bad}
        results[label] = {'rows': len(group), 'max_wait': int(data.need.max()), 'models': summary}
        print(label, len(group), {f: summary[f]['missed'] for f in summary}, flush=True)
    full = cycles + hidden
    results['all_cycles_minimum_move_window'] = next(
        i for i in range(1, 25) if cycle_tables(full, i)[1] is not None)
    results['unseen_patterns'] = sum(moves(x, k) not in table for x in blind)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('fit', 'test'))
    parser.add_argument('file', type=Path, help='training JSON to write or read')
    parser.add_argument('--out', type=Path, help='test results JSON')
    args = parser.parse_args()
    if args.mode == 'fit':
        path, result = args.file, fit()
    else:
        if not args.out or args.out.resolve() == args.file.resolve():
            parser.error('use --out with a separate result file')
        path, result = args.out, evaluate(json.loads(args.file.read_text()))
    path.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions for this experiment.")
    main()
