"""Compare the 1494 lap statistics with two random partial-map models.

No simulation for S1, U1, S2 or cycle counts. See notes/1494-laps.md for
the derivation and SmallMachine1494LapCheck.py for exhaustive small tests.
"""
import csv
from math import exp, fsum, log1p, prod
from pathlib import Path
import sys
from typing import NamedTuple


class Phase(NamedTuple):
    n: int      # live vertices
    r: int      # active, i.e. have a live outgoing A-edge
    two: int    # vertices receiving two A-edges
    a: int      # incoming A-edges landing at active vertices
    b: int      # active vertices receiving two A-edges


class Level(NamedTuple):
    height: int
    starts: tuple
    images: tuple
    c1: int
    c2: int
    phases: tuple


def read_levels(path, parity):
    """Reject incomplete or inconsistent side logs using the PR 98 census."""
    rows = path.read_text().splitlines()
    reference = parity.read_text().splitlines()
    assert len(rows) == len(reference) == 170
    for h, (row, check) in enumerate(zip(rows, reference), 1):
        v = list(map(int, row.split()))
        assert len(v) == 27 + 24*5 and v[0] == h
        _, c1, c2, *rest = v
        starts, images = tuple(rest[:12]), tuple(rest[12:24])
        phases = tuple(Phase(*v[i:i+5]) for i in range(27, len(v), 5))
        height, live, peak, *words = check.split()
        assert (h, sum(p.n for p in phases), max(p.n for p in phases)) == (
            int(height), int(live), int(peak))
        assert all(len(w) % 24 == 0 for w in words)
        laps = [len(w)//24 for w in words]
        assert (c1, c2) == (laps.count(1), laps.count(2))
        assert c1+c2 == len(laps), 'B reference contains a longer cycle'
        for counts in (starts, images):
            assert all(x >= y for x, y in zip((phases[0].r,) + counts, counts))
            assert counts[-1] >= sum(laps)
        assert all(x >= y for x, y in zip(starts, images))
        for i, (n, r, two, a, b) in enumerate(phases):
            incoming = phases[i-1].r
            assert 0 <= r <= n and 0 <= b <= two
            assert 2*b <= a <= r+b
            assert 2*(two-b) <= incoming-a <= n-r+two-b
        yield Level(h, starts, images, c1, c2, phases)


def expectations(phases, fixed):
    """Expected S1, S2 (reuse the map), cycles of least length 1 and 2."""
    r0 = phases[0].r
    if any(p.r == 0 for p in phases):
        return 0., 0., 0., 0.
    one, two, merge = [], [], []
    for i, p in enumerate(phases):
        # Edge into phase i. Given its first target is active, the next
        # edge from a different source can merge or hit another active target.
        if fixed:
            m = phases[i-1].r
            one.append(p.a / m)
            two.append((p.a*(p.a-1)-2*p.b)/(m*(m-1)) if m > 1 else 0.)
            merge.append(2*p.b/(p.a*(m-1)) if p.a and m > 1 else 0.)
        else:
            one.append(p.r / p.n)
            two.append(p.r*(p.r-1)/p.n**2)
            merge.append(1 / p.n)
    c1 = prod(one)
    # The first lap has to end at an active vertex for a second lap.
    # A return to the start succeeds automatically. Otherwise merge with
    # lap one or continue distinctly. The final landing need only be live.
    success = 1.
    for i in range(len(phases)-1, 0, -1):
        success = merge[i] + (two[i]/one[i] if one[i] else 0.) * success
    s1 = r0 * prod(one[1:])
    s2 = c1 * (1 + (r0-1)*success)
    return s1, s2, c1, prod(two)/2


def sample_counts(dist, n, marked, twice=False):
    """If k items are drawn without replacement, count marked ones.

    dist[k] weights the sample size. In the second pass each draw already
    contributes one slot, so add the number of doubly occupied items to k.
    Compute each hypergeometric row by ratios on either side of its mode.
    """
    result = [0.] * ((2 if twice else 1)*(len(dist)-1)+1)
    for k, weight in enumerate(dist):
        if not weight:
            continue
        assert k <= n
        lo, hi = max(0, k-(n-marked)), min(k, marked)
        start = k if twice else 0
        if lo == hi:
            result[start+lo] += weight
            continue
        mode = (k+1)*(marked+1)//(n+2)
        row = [0.] * (hi+1)
        row[mode] = 1.
        for j in range(mode, hi):
            row[j+1] = row[j] * (marked-j)*(k-j)/((j+1)*(n-marked-k+j+1))
        for j in range(mode, lo, -1):
            row[j-1] = row[j] * j*(n-marked-k+j)/((marked-j+1)*(k-j+1))
        factor = weight / fsum(row)
        for j in range(lo, hi+1):
            result[start+j] += row[j]*factor
    return result


def uniform_step(dist, n, sources, cap):
    """k targets attract Binomial(sources, k/n) uniform preimages."""
    result = [0.] * (min(sources, cap)+1)
    for k, weight in enumerate(dist):
        if not weight:
            continue
        assert k <= n
        # Start from the nearer end of the binomial distribution.
        rev = 2*k > n
        j = n-k if rev else k
        mass = exp(sources*log1p(-j/n))
        assert mass > 0
        ratio = j/(n-j)
        for i in range((sources if rev else min(sources, cap))+1):
            out = sources-i if rev else i
            if out <= cap:
                result[out] += weight*mass
            mass *= (sources-i)*ratio/(i+1)
    return result


def expected_image(phases, fixed, cap=128):
    """Follow a uniformly chosen endpoint backwards through the phase maps.

    Drop paths exceeding cap. The lost probability bounds the omitted
    contribution per endpoint. Increase the cap if the loss is material.
    """
    if any(p.r == 0 for p in phases):
        return 0.
    root = phases[0]
    if fixed:
        # The final phase points to one of the n0 endpoints. Its actual
        # indegree histogram includes inactive as well as active vertices.
        single = phases[-1].r - 2*root.two
        dist = [(root.n-single-root.two)/root.n, single/root.n, root.two/root.n]
        for p in phases[:0:-1]:
            # Preimages are a uniform subset of active vertices in this phase.
            nonzero = p.a-p.b
            counts = sample_counts(dist, p.r, nonzero)
            dist = sample_counts(counts, nonzero, p.b, twice=True)[:cap+1]
    else:
        dist = [0., 1.]
        for i in range(len(phases)-1, -1, -1):
            dist = uniform_step(dist, phases[(i+1)%len(phases)].n, phases[i].r, cap)
    lost = 1 - fsum(dist)
    if lost > 1e-10 and cap < 512:
        return expected_image(phases, fixed, cap*2)
    if abs(lost) > 1e-10:
        raise ArithmeticError(f"preimage probability discrepancy {lost}")
    return root.n * fsum(dist[1:])


def compare(level):
    s1, s2 = level.starts[:2]
    u1, u2 = level.images[:2]
    row = dict(height=level.height, n=level.phases[0].n, s1=s1, u1=u1,
               merged=s1-u1, s2=s2, u2=u2, c1=level.c1, c2=level.c2)
    for fixed, name in [(False, 'uniform'), (True, 'degree')]:
        es1, es2, ec1, ec2 = expectations(level.phases, fixed)
        eu1 = expected_image(level.phases, fixed)
        assert -1e-6 <= eu1 <= es1+1e-6 and es2 <= es1+1e-6
        for key, val in zip(('s1','u1','merged','s2','c1','c2'),
                            (es1, eu1, es1-eu1, es2, ec1, ec2)):
            row[name+'_'+key] = format(val, '.11g')
    return row


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification")
    results = Path(__file__).resolve().parents[1] / 'results'
    path = Path(sys.argv[1]) if len(sys.argv)>1 else results/'1494-laps.log.txt'
    for level in read_levels(path, results/'1494-boundary-b.log.txt'):
        row = compare(level)
        if level.height == 1:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
