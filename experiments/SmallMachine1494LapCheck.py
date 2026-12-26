"""Checks for the optional census measurements.

Format for a schedule of length p, all integers on one line per height:
    h C1 C2 S1 ... S12 U1 ... U12 (n r two a b) repeated p times.
C is the count of cycles of that least period in laps. S counts starts
and U counts distinct endpoints. Phase fields are defined in LapModels.
"""
from collections import Counter
from itertools import permutations, product
from math import comb, isclose
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from SmallMachine1494LapModels import Phase, expectations, expected_image, read_levels
from SmallMachine1494LapSample import degree, uniform
from SmallMachine1494RateCheck import one_lap, periods, strips, problem


def counts(maps, sizes):
    phases = []
    for i, f in enumerate(maps):
        inc = Counter(maps[i-1].values())
        assert all(x < sizes[i] for x in inc) and max(inc.values(), default=0) <= 2
        phases.append(Phase(sizes[i], len(f), sum(n == 2 for n in inc.values()),
                            sum(inc[x] for x in f), sum(inc[x] == 2 for x in f)))
    return phases


def brute_force(sizes, maps, fixed):
    """Average over every admissible wiring of a tiny graph."""
    opts = []
    for i, f in enumerate(maps):
        if fixed:
            choices = permutations(f.values())
        else:
            choices = product(range(sizes[(i+1) % len(maps)]), repeat=len(f))
        opts.append([dict(zip(f, destinations)) for destinations in choices])
    totals = [0]*6
    number = 0
    for wiring in product(*opts):
        ret = one_lap(wiring)
        lengths = periods(ret)
        obs = (len(ret), sum(y in ret for y in ret.values()), lengths.count(1),
               lengths.count(2), len(set(ret.values())),
               len({ret[y] for y in ret.values() if y in ret}))
        totals = [x+y for x, y in zip(totals, obs)]
        number += 1
    return [s/number for s in totals]


def sample_tree(phases, fixed):
    """Replace random choices by enumeration of every branch of a tiny trial."""
    class Fork(Exception):
        pass

    class Trial:
        def __init__(self, path):
            self.path = iter(path)

        def choose(self, weights):
            try:
                return next(self.path)
            except StopIteration:
                raise Fork(weights) from None

        def randrange(self, n):
            return self.choose([1/n]*n)

        def binomialvariate(self, n, p):
            return self.choose([comb(n, k)*p**k*(1-p)**(n-k) for k in range(n+1)])

    tree = [((), 1.)]
    mass = [0., 0., 0.]
    while tree:
        path, prob = tree.pop()
        try:
            hit = (degree if fixed else uniform)(Trial(path), phases)
        except Fork as err:
            tree.extend((path+(i,), prob*w) for i, w in enumerate(err.args[0]) if w)
        else:
            mass[hit] += prob
    assert isclose(sum(mass), 1)
    n = phases[0].n
    return n*(mass[1]+mass[2]), n*mass[2]


def check_models():
    cases = [
        ([3], [{0: 0, 1: 0}]),
        ([2, 3], [{}, {0: 0}]),
        ([2, 2], [{0: 0, 1: 1}, {0: 1, 1: 0}]),
        ([3, 3], [{0: 0, 1: 0, 2: 2}, {0: 1, 1: 1, 2: 0}]),
        ([4, 3], [{0: 1, 1: 2, 3: 2}, {0: 3, 2: 2}]),
        ([4, 3, 2], [{0: 1, 2: 0, 3: 0}, {0: 1, 2: 1}, {0: 1, 1: 0}]),
        ([3, 4, 3], [{0: 0, 1: 1}, {0: 0, 1: 0, 3: 2}, {0: 2, 2: 2}]),
    ]
    for sizes, maps in cases:
        phases = counts(maps, sizes)
        for fixed in (False, True):
            theory = (*expectations(phases, fixed), expected_image(phases, fixed))
            actual = brute_force(sizes, maps, fixed)
            for x, y in zip(sample_tree(phases, fixed), actual[-2:]):
                assert isclose(x, y, rel_tol=1e-10, abs_tol=1e-12), (fixed, x, y, sizes)
            for x, y in zip(theory, actual[:5]):
                assert isclose(x, y, rel_tol=1e-12, abs_tol=1e-14), (sizes, fixed, theory, actual)
    print(f"Both models match full enumeration on {len(cases)} tiny graphs")


def check_log(path, trace, height):
    lines = path.read_text().splitlines()
    assert len(lines) == height
    for h, edges in strips(trace, height):
        live = [{x for x, *_ in layer} for layer in edges]
        maps = [{x: y for x, y, q, _ in e if q == 0} for e in edges]
        for i, f in enumerate(maps):
            assert set(f.values()) <= live[(i+1) % len(live)]
        # Relabel all phases to test the compact graph's numerical summaries.
        ids = [{x: i for i, x in enumerate(sorted(nodes))} for nodes in live]
        indexed = [{ids[i][x]: ids[(i+1) % len(live)][y] for x, y in f.items()}
                   for i, f in enumerate(maps)]
        phases = counts(indexed, list(map(len, live)))
        ret = one_lap(maps)
        lengths = periods(ret)
        starts, images, pos = [], [], list(live[0])
        for _ in range(12):
            pos = [ret[x] for x in pos if x in ret]
            starts.append(len(pos))
            images.append(len(set(pos)))
        expected = [h, lengths.count(1), lengths.count(2), *starts, *images]
        for phase in phases:
            expected.extend(phase)
        assert list(map(int, lines[h-1].split())) == expected, h


def check_index(index):
    trace = [divmod(code, 2) for _, code in problem()]
    with TemporaryDirectory() as folder:
        def run(height, anchor):
            path = Path(folder) / f"{anchor}.log"
            line = [len(trace), height] + [2*q+b for q, b in trace]
            out = subprocess.check_output([index, str(anchor), path],
                                          input=' '.join(map(str, line))+'\n', text=True)
            return path, out
        explicit, a = run(100, 100)
        compact, b = run(100, 83)
        assert a == b and explicit.read_bytes() == compact.read_bytes()
        short, _ = run(62, 45)
        assert short.read_text().splitlines() == explicit.read_text().splitlines()[:62]
        check_log(short, trace, 62)
    print("Explicit and compact through 100 agree, all fields match Python through 62")


def check_saved():
    """Verify the finite survival cutoff using the PR 98 cycle list."""
    results = Path(__file__).resolve().parents[1] / 'results'
    levels = list(read_levels(results/'1494-laps.log.txt', results/'1494-boundary-b.log.txt'))
    # Every phase-zero cycle point is in every image. The reference has
    # only cycles of one or two laps, so equality of counts identifies them.
    for level in levels:
        h = level.height
        cyclic = level.c1 + 2*level.c2
        assert level.images[8] == cyclic
        assert level.images[7] == cyclic + (h == 169)
        if h == 169:
            assert level.starts[7:9] == (3, 0)
    assert [l.height for l in levels if l.c1 and l.images[6] > l.c1] == [164, 165]
    assert sum(l.starts[8] for l in levels) == 194
    print("Saved counts match the reference and the nine-lap cutoff through 170")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification")
    check_models()
    check_saved()
    if len(sys.argv) > 1:
        check_index(Path(sys.argv[1]).resolve())
