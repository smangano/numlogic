"""Full-word product comparisons on shortcut Collatz endpoints. Python 3.10+."""
import argparse
import csv
import math
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
from pathlib import Path

MODULI = (2, 6, 12)
P = 1 / math.log2(3)
RATE = 1 + P * math.log2(P) + (1 - P) * math.log2(1 - P)
SEED = 202612180126
GRID = (
    [("fixed", 256, d) for d in [*range(40, 101, 2), *range(110, 241, 10)]]
    + [("replica", d + 64, d) for d in range(40, 121, 20)]
    + [("wide", 2*d + 256, d) for d in range(40, 481, 20)]
)


def top(x):
    """Presence of a zero and parity of the leading run of ones."""
    n = x.bit_length()
    complement = ((1 << n) - 1) ^ x
    return (complement != 0, (n - complement.bit_length()) & 1)


def sign_bit(x):
    return x.bit_count() & 1


def signature(x):
    return x.bit_length() & 1, top(x), sign_bit(x)


def endpoint(odd, bits, mask, factor, neg_inverse, high):
    """Reconstruct a seed and its endpoint given the odd positions and high bits."""
    b = 0
    for j in odd:
        b = 3 * b + bits[j]
    a = (neg_inverse * b) & mask
    x = high * (mask + 1) + a
    return x, (factor*x + b) >> len(bits)


def strata(n, d):
    """Return exact numerical baseline and all strata potentially contributing."""
    assert n > d >= 1
    q = 1 << d
    low = 1 << (n - 1)
    gt = 0
    active = []
    for s in range(d + 1):
        factor = 3**s
        weight = math.comb(d, s)
        # B is largest when all s odd positions are as late as possible.
        max_b = (factor - (1 << s)) << (d - s)
        if factor < q:
            # Verify y < x uniformly on this grid, without a real-log comparison.
            if max_b >= (q - factor) * low:
                raise ValueError("Increase n to certify the numerical baseline")
            continue
        gt += weight
        lo = ((factor * low) >> d).bit_length() - n
        hi = ((factor * (2*low - 1) + max_b) >> d).bit_length() - n
        first = max(1, lo)
        eligible = [L for L in MODULI if (first + L - 1)//L * L <= hi]
        if eligible:
            active.append((s, weight, eligible))
    return gt / q, active


def summarize(rows, L):
    """Stratified means, standard errors and paired ratio standard error."""
    averages = [0.] * 3
    variances = [0.] * 3
    for w, count, hits in rows:
        for j, total in enumerate(hits[L]):
            p = total / count
            averages[j] += w * p
            variances[j] += w*w * p * (1-p) / (count-1)
    base, lead, both = averages
    ratio = both / base
    var = 0.
    for w, count, hits in rows:
        b, _, a = hits[L]
        # Linearize the ratio using the paired variable A - ratio * B.
        squares = a * (1-ratio)**2 + (b-a) * ratio**2
        var += w*w * (squares - (a-ratio*b)**2/count) / (count*(count-1))
    return dict(width=base, width_se=math.sqrt(variances[0]), leading=lead,
                full=both, full_se=math.sqrt(variances[2]),
                retained=ratio, retained_se=math.sqrt(var)/base,
                sign_given_leading=both/lead)


def run(setting):
    grid, n, d, anchor = setting
    rng = random.Random((SEED << 32) + (n << 16) + d)
    gt, active = strata(n, d)
    largest = {L: max(w for _, w, allowed in active if L in allowed) for L in MODULI}
    bits = [1 << j for j in range(d)]
    q = 1 << d
    high_bit = 1 << (n-d-1)
    positions = range(d)
    rows = []
    for s, w, allowed in active:
        share = max(w / largest[L] for L in allowed)
        draws = max(64, math.ceil(anchor * share**0.65))
        factor = 3**s
        inv = -pow(factor, -1, q)
        hits = {L: [0, 0, 0] for L in MODULI}
        for _ in range(draws):
            high = high_bit | rng.getrandbits(n-d-1)
            odd = sorted(rng.sample(positions, s))
            x, y = endpoint(odd, bits, q-1, factor, inv, high)
            g = y.bit_length() - n
            if g <= 0 or g % 2:
                continue
            leading = top(x) == top(y)
            full = leading and sign_bit(x) == sign_bit(y)
            for L in MODULI:
                if g % L == 0:
                    assert L in allowed
                    hits[L][0] += 1
                    hits[L][1] += leading
                    hits[L][2] += full
        rows.append((w / q, draws, hits))
    return [dict(grid=grid, n=n, d=d, L=L, draws=sum(r[1] for r in rows),
                 numerical=gt, **summarize(rows, L)) for L in MODULI]


def simulate(workers, anchor, outfile):
    jobs = [(*setting, anchor) for setting in GRID]
    with ProcessPoolExecutor(workers) as pool:
        data = []
        for results in pool.map(run, jobs):
            data.extend(results)
            r = results[1]
            print(r["grid"], r["d"], r["draws"], f'L6 retained {r["retained"]:.4f}',
                  file=sys.stderr, flush=True)
    with outfile.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(data[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)


def automata(x):
    """Literal finals for all 16 two-state tables, initial state 0."""
    finals = []
    for table in product(range(2), repeat=4):
        q = 0
        for bit in range(x.bit_length()):
            q = table[2*((x >> bit) & 1) + q]
        finals.append(q)
    return tuple(finals)


def direct(x, d):
    for _ in range(d):
        x = (3*x+1)//2 if x & 1 else x//2
    return x


def exact_check(n, d):
    """Compare direct dynamics and reconstruction, including every high part."""
    bits = [1 << j for j in range(d)]
    q = 1 << d
    seen = set()
    totals = [0] * (1 + 2*len(MODULI))
    truth = totals.copy()
    baseline, active = strata(n, d)
    eligible = {s: allowed for s, _, allowed in active}
    for s in range(d+1):
        factor = 3**s
        inv = -pow(factor, -1, q)
        for odd in combinations(range(d), s):
            for t in range(1 << (n-d-1), 1 << (n-d)):
                x, y = endpoint(odd, bits, q-1, factor, inv, t)
                assert x.bit_length() == n and x not in seen
                seen.add(x)
                z = x
                for i in range(d):
                    assert (z & 1) == (i in odd)
                    z = direct(z, 1)
                assert y == z
                totals[0] += y > x
                g = y.bit_length()-n
                for i, L in enumerate(MODULI):
                    if g > 0 and g % L == 0:
                        assert L in eligible[s]
                        totals[1+2*i] += 1
                        totals[2+2*i] += signature(x) == signature(y)
    for x in range(1 << (n-1), 1 << n):
        y = direct(x, d)
        truth[0] += y > x
        for i, L in enumerate(MODULI):
            if y.bit_length() > n and y.bit_length() % L == n % L:
                truth[1+2*i] += 1
                truth[2+2*i] += automata(x) == automata(y)
    assert len(seen) == 1 << (n-1)
    assert totals == truth and baseline == truth[0] / len(seen)
    print(f"n={n}, d={d}, direct and reconstructed counts {totals}")


def checks():
    from fractions import Fraction

    classes, reverse = {}, {}
    for x in range(1, 1 << 13):
        a, b = signature(x), automata(x)
        assert classes.setdefault(a, b) == b and reverse.setdefault(b, a) == a
    assert len(classes) == 10
    print("16 DFA tables and the four features agree on 8191 words, 10 classes")
    for n, d in [(10, 6), (12, 8), (16, 12)]:
        exact_check(n, d)
    # A rational interval cover, in increasing order of left endpoints.
    end = Fraction(1)
    for m, j in [(7, 53), (2, 15), (4, 30), (6, 45), (1, 7), (3, 22), (5, 37)]:
        start = Fraction(1 << (12*m), 3**j)
        assert start < end < 19*start/16
        end = 19*start/16
    assert end > 3 and 3**(144-53) > 2**144
    print("Exact open-interval cover of [1,3] verified")
    for h in range(1, 513):
        N = 1 << (8*h-1).bit_length()
        mismatches = sum(sign_bit(j) != sign_bit(j+h) for j in range(N-h))
        assert 3 * (mismatches + h) >= N
    print("Non-carrying mismatch estimate checked for shifts 1 through 512")
    for A in range(3, 128, 2):
        for C in range(2*A+1):
            h = (A-1)//2 + C % 2
            N = 1 << (8*h-1).bit_length()
            for start in (0, 6*N):
                hits = sum(sign_bit(t) == sign_bit(A*t+C)
                           for t in range(start, start + 2*N))
                # Classical correlation gives 5/48 of each sign, versus 1/16 directly.
                assert 48 * min(hits, 2*N - hits) >= 5 * (2*N)
    print("Pairing bound checked for odd factors 3 through 127, 0 <= C <= 2A")


def slope(rows, key):
    from statistics import mean
    ds = [r["d"] for r in rows]
    mid = mean(ds)
    values = [-math.log2(r[key] * math.sqrt(r["d"])) for r in rows]
    return sum((d-mid)*v for d, v in zip(ds, values)) / sum((d-mid)**2 for d in ds)


def report(outfile):
    from statistics import mean
    with outfile.open() as f:
        data = [{k: float(v) if k != "grid" else v for k, v in r.items()}
                for r in csv.DictReader(f)]
    assert [(r["grid"], r["n"], r["d"], r["L"]) for r in data] == [
        (*setting, L) for setting in GRID for L in MODULI]
    print(f'{int(sum(r["draws"] for r in data if r["L"] == 2))} draws shared across L')
    print(f'Predicted slope {RATE:.8f}')
    for grid in ("fixed", "wide"):
        for L in MODULI:
            rows = [r for r in data if r["grid"] == grid and r["L"] == L]
            print(grid, L, "slopes numerical / width / full",
                  *(f"{slope(rows, key):.6f}" for key in ("numerical", "width", "full")))
            for lower, upper in [(40, 100), (110, 240), (260, 480)]:
                batch = [r for r in rows if lower <= r["d"] <= upper]
                if batch:
                    rs = [r["retained"] for r in batch]
                    print(f"  d={lower}-{upper}, mean retained {mean(rs):.4f}, "
                          f"range {min(rs):.4f}-{max(rs):.4f}, "
                          f'mean sign match {mean(r["sign_given_leading"] for r in batch):.4f}')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--simulate", action="store_true", help="regenerate the CSV")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("product-density.csv"))
    args = parser.parse_args()
    if not __debug__:
        parser.error("checks require assertions, run without -O")
    checks()
    if args.simulate:
        simulate(args.workers, 16000, args.output)
    report(args.output)
