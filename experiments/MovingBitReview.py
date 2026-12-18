"""Independent replay of claude/review/checks/moving_bit_checks.py.

Same seeds and sparsity. No width prefilter, and check every projection.
Uses Python 3.10+ without NumPy.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import chain
from multiprocessing import Pool
import os
from random import Random


def trials(q, seed):
    """Match the order of draws in Claude's random_rule."""
    rng = Random(seed)

    def sparse(k):
        return sum(1 << i for i in range(3*k) if rng.random() < .35)

    for _ in range(3000):
        forms = (sparse(q),) + tuple(sparse(j) for j in range(1, q))
        yield rng.choice((-1, 0, 1)), forms


@lru_cache(maxsize=4)
def variables(d):
    """One integer per variable, one bit per assignment."""
    def column(i):
        if d < 3:
            return sum(((a >> i) & 1) << a for a in range(1 << d))
        if i < 3:
            pattern = bytes([(0xaa, 0xcc, 0xf0)[i]])
        else:
            pattern = b'\0' * (1 << (i-3)) + b'\xff' * (1 << (i-3))
        return int.from_bytes(pattern * ((1 << (d-3)) // len(pattern)), 'little')
    return tuple(column(i) for i in range(d))


def xor(values):
    result = 0
    for x in values:
        result ^= x
    return result


def extinction(rule, n):
    """Return 0 for a periodic witness, else the exact extinction time."""
    h, forms = rule
    q = len(forms)
    # Shift the output frame so the tested bit reads itself.
    taps = [tuple((k//3)*n + (i+k%3-1-h) % n for k in range(3*q) if form >> k & 1)
            for form in forms for i in range(n)]

    def tick(state):
        out = [xor(state[k] for k in row) for row in taps]
        for i in range(n):
            out[i] &= state[i]
        return out

    # Try all choices of A. The other tracks in the sampled rules are
    # triangular, so append them in order. Only reject on an actual witness.
    profile = list(variables(n))
    for j in range(n, q*n):
        profile.append(xor(profile[k] for k in taps[j]))
    changes = 0
    for old, new in zip(profile, tick(profile)):
        changes |= old ^ new
    if changes.bit_count() < (1 << n) - 1:  # More fixed profiles than just zero.
        return 0

    state = variables(q*n)
    for t in range(1, 41):
        state = tick(state)
        if not any(state):
            return t
    raise RuntimeError(f"Unresolved at time 40: {rule}, width {n}")


def audit(rule):
    nmax = 10 if len(rule[1]) == 2 else 7
    return os.getpid(), tuple(extinction(rule, n) for n in range(1, nmax+1))


def unrestricted():
    rng = Random(4)
    for _ in range(3000):
        yield tuple(rng.getrandbits(9) for _ in range(5)), rng.randrange(1, 8)


def matches(draw):
    forms, v = draw
    x = variables(9)

    def linear(mask):
        return xor(x[i] for i in range(9) if mask >> i & 1)

    g = linear(forms[3]) & linear(forms[4])
    out = [linear(forms[k]) ^ (g if v >> k & 1 else 0) for k in range(3)]
    hits = []
    for ell in range(1, 8):
        y = xor(out[k] for k in range(3) if ell >> k & 1)
        if any(y & ~xor(x[3*k+h] for k in range(3) if ell >> k & 1) == 0 for h in range(3)):
            hits.append((ell & v).bit_count() % 2)
    return (hits[0] if hits else None), tuple(sorted(set(hits)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=os.cpu_count())
    args = parser.parse_args()
    with Pool(args.jobs) as pool:
        checked = list(pool.imap(audit, chain(trials(2, 21), trials(3, 31)), chunksize=1))
        print('Workers used:', len({pid for pid, _ in checked}))
        for q, offset in ((2, 0), (3, 3000)):
            rows = [r for _, r in checked[offset:offset+3000]]
            passing = [r for r in rows if r[2*q]]
            odd_pass = [r for r in rows if all(r[0:5:2])]
            print('q', q, 'trials', len(rows), 'pass single width', len(passing),
                  'fail elsewhere', sum(not all(r) for r in passing),
                  'would miss by prefilter', sum(not all(r[:3]) for r in passing),
                  'pass 1,3,5', len(odd_pass), 'max time', max(map(max, passing)))
        hits = pool.map(matches, unrestricted())
        print('First witness:', Counter(h[0] for h in hits))
        print('All witness types:', Counter(h[1] for h in hits))


if __name__ == '__main__':
    main()
