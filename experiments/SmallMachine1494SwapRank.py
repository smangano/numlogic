"""Exact certificate for three-tick disagreement weights on 1494 columns.

Run with Python 3, no packages. Use --write FILE to save 3,045 witnesses
or --check FILE to replay them without the generator. See
notes/1494-swap-runs.md for the proof and the distinction between two
arbitrary tracks and two prescribed rotations of the same orbit.

A word encodes cells by twice the entering state plus the EMITTED bit.
Each line is a pair of words on cycles of the upward column map U.
Monotonicity around that joint cycle forces an equality, so the row is
the difference of the two window histograms before and after one U step.
"""
import argparse
from itertools import combinations, product
from pathlib import Path
from random import Random


def require(ok, why):
    if not ok:
        raise ValueError(why)


# Generator. The choices affect how quickly we find an independent set.
# Neither the coverage of the choices nor the generator's rank is trusted.
def advance(w):
    return bytes(2*((a//2+1) % 3)*(a % 2) + ((b % 2) ^ int(b >= 2))
                 for a, b in zip(w, w[1:]+w[:1]))


def recurrent(n):
    seen, live = set(), set()
    for seed in product((0, 1), repeat=n):
        x, path = bytes(seed), []
        while x not in seen:
            seen.add(x)
            path.append(x)
            x = advance(x)
        if x in path:
            live.update(path[path.index(x):])
    return sorted(live)


def generate():
    rng = Random(0)
    key, basis = {}, {}
    for n in range(4, 16):
        words = recurrent(n)
        triples = {w: [(w+w)[t:t+3] for t in range(n)] for w in words}
        rows = {w: triples[w] + triples[advance(w)] for w in words}
        for _ in range(6500):
            a, b = rng.choice(words), rng.choice(words)
            row = 0
            for x, y in zip(rows[a], rows[b]):
                if x != y:
                    pair = (x, y) if x < y else (y, x)
                    row ^= 1 << key.setdefault(pair, len(key))
            while row:
                j = row.bit_length()-1
                if j not in basis:
                    basis[j] = row
                    yield ''.join(map(str, a)) + ' ' + ''.join(map(str, b))
                    if len(basis) == 3045:
                        return
                    break
                row ^= basis[j]
    raise RuntimeError("independent witness set incomplete")


# Verifier. Rebuild the scanner from its base-six digits. Compute the
# output state and invert each emission independently of advance().
TABLE = [divmod(1494 // 6**j % 6, 2) for j in range(6)]
DECODE = {(j//2, e): j % 2 for j, (_, e) in enumerate(TABLE)}


def upward(w, cyclic=True):
    x = [DECODE[divmod(c, 2)] for c in w]
    nxt = x[1:] + (x[:1] if cyclic else [])
    return tuple(2*TABLE[2*(c//2)+b][0]+e for c, b, e in zip(w, x, nxt))


def language(depth, alphabet=range(6)):
    # Each step drops the last position when calculating a finite window.
    words = set(product(alphabet, repeat=3+depth))
    for _ in range(depth):
        words = {upward(w, False) for w in words}
    return words


def alphabet_check():
    triples = language(3)
    contexts = {t[:2] for t in triples}
    require(len(triples) == 82 and len(contexts) == 24, "wrong window sizes")
    require(contexts == {t[1:] for t in triples}, "inconsistent contexts")
    require(language(2, (0, 1)) <= triples, "legal depth two not covered")
    extra = language(2) - triples
    require(extra == {(a, 1, b) for a in (2, 4) for b in (0, 1)}, "depth two")
    # Free depth two has a transient example. 023 -> 104 -> 211 -> 133.
    w = (0, 2, 3)
    require(upward(upward(w)) == (2, 1, 1), "missing free witness")

    # Every two-letter context can be followed by a path of the same
    # length to 00. Pair any two of those paths to reach the diagonal.
    reach = {(0, 0)}
    for _ in range(len(contexts)):
        reach = {t[:2] for t in triples if t[1:] in reach}
        if reach == contexts:
            break
    require(reach == contexts, "potential dimension not certified")
    print("82 triples, 24 contexts, all context pairs connect to the diagonal")
    return {pair: i for i, pair in enumerate(combinations(sorted(triples), 2))}


def verify(lines):
    keys = alphabet_check()
    known, pivots = set(), {}

    def parse(s):
        require(4 <= len(s) <= 15 and set(s) <= set('012345'), "invalid ring")
        w = tuple(map(int, s))
        if w not in known:
            path = set()
            x = w
            while x not in path and x not in known:
                path.add(x)
                x = upward(x)
            require(x == w, f"{s} is not itself on a U-cycle")
            known.update(path)
        return w

    def parity(a, b):
        z = 0
        for t in range(len(a)):
            u, v = (a+a)[t:t+3], (b+b)[t:t+3]
            if u != v:
                z ^= 1 << keys[tuple(sorted((u, v)))]
        return z

    for line in lines:
        a, b = map(parse, line.split())
        require(len(a) == len(b), "different ring lengths")
        row = parity(a, b) ^ parity(upward(a), upward(b))
        # Eliminate from the other end using an independent column order.
        while row and (row & -row) in pivots:
            row ^= pivots[row & -row]
        require(row, "dependent or duplicate row")
        pivots[row & -row] = row
    require(len(pivots) == 3045, "wrong rank")
    print("verified recurrent pairs:", len(pivots))
    print("binary rank:", len(pivots), "of", len(keys),
          "  real nullity at most:", len(keys)-len(pivots))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--write', type=Path)
    group.add_argument('--check', type=Path)
    args = parser.parse_args()
    lines = args.check.read_text().splitlines() if args.check else list(generate())
    verify(lines)
    if args.write:
        args.write.write_text('\n'.join(lines)+'\n')


if __name__ == '__main__':
    main()
