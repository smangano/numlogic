"""Classify a rational Collatz cycle under the carry switch at all bit positions.

Run with --word 1110100, --rational 73/47 --limit 7, or --census 12.
The limit for a rational input only bounds the search for its period.
For a word, all tests are exact and there is no cutoff on k.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from typing import Optional


def rational_word(start, limit):
    """Use the odd-denominator shortcut map, requiring the given point to return."""
    if start.denominator % 2 == 0 or not start:
        raise ValueError("use a nonzero rational number with odd denominator")
    x, bits = start, []
    for _ in range(limit):
        bit = x.numerator % 2
        bits.append(str(bit))
        x = ((1 + 2*bit)*x + bit) / 2
        if x == start:
            return ''.join(bits)
    raise ValueError(f"no return in {limit} steps, supply a word or increase --limit")


@dataclass(frozen=True)
class Lift:
    k: int
    stride: int  # zero means an isolated cutoff
    a: int
    z: int
    d: int

    def seed(self, j=0):
        if j < 0 or (j and not self.stride):
            raise ValueError("index outside progression")
        x, r = divmod(self.a + (self.z << (self.k + self.stride*j)), self.d)
        assert r == 0
        return x

    def __str__(self):
        family = f" + {self.stride}j" if self.stride else " only"
        return f"k = {self.k}{family}    x = ({self.a} + {self.z} * 2^k) / {self.d}"


@dataclass
class Result:
    start: Fraction
    lifts: list
    first: Optional[int] = None
    period: Optional[int] = None

    @property
    def recurring(self):
        return [item for item in self.lifts if item.stride]


def advance(w, p, state, reset):
    """Each bit in these masks represents a different time in the orbit.
    State is (input column, rows in carry one, rows in carry two).
    """
    b, one, two = state
    needed = (b >> 1) | ((b & 1) << (p - 1))
    col = needed ^ one
    ones_read = w & col
    new_one = two & ~col
    if reset:
        return col, new_one, ones_read
    return col, new_one | (ones_read & ~(one | two)), ones_read & (one | two)


def high_masks(w, p, state, bound):
    """Follow forced high digits. Optional width theorem accelerates rejection.
    Return correction masks, one per odd tick, in chronological order.
    """
    marks = []
    seen = set()
    while any(state):
        if state in seen or (bound is not None and len(marks) > bound):
            return None
        seen.add(state)
        _, one, two = state
        state = advance(w, p, state, True)
        marks.append(state[0] & w & ~(one | two))
    masks = []
    for i in range(p):
        if w >> i & 1:
            masks.append(sum(((b >> i) & 1) << j for j, b in enumerate(marks)))
    return masks


def classify(word, fast=True):
    """Primitive words in time order. Output includes finite exceptions.
    With fast=False use only the repeated-column test for termination.
    """
    if not word or '1' not in word or set(word) - {'0', '1'}:
        raise ValueError("use a binary parity word containing a one")
    if word in (word + word)[1:-1]:
        raise ValueError("use the shortest repeating word")
    p, s = len(word), word.count('1')
    w = int(word[::-1], 2)
    odds = [i for i in range(p) if w >> i & 1]
    weights = [(1 << i)*3**(s-1-j) for j, i in enumerate(odds)]
    a, d = sum(weights), (1 << p) - 3**s
    start = Fraction(a, d)
    if fast and (d < 0 or p > 2*s):
        return Result(start, [])
    depth = s + 2*(s & -s) if p == 2*s else s
    state = w, 0, w
    seen, hits = {}, []
    while state not in seen:
        k = len(seen) + 1
        seen[state] = k
        masks = high_masks(w, p, state, depth if fast else None)
        if masks is not None:
            z = 2*sum(x*y for x, y in zip(weights, masks))
            assert d > 0 and (a + z*pow(2, k, d)) % d == 0
            g = gcd(gcd(a, z), d)
            hits.append((k, a//g, z//g, d//g))
        state = advance(w, p, state, False)
    first = seen[state]
    period = len(seen)+1-first
    lifts = [Lift(k, period if k >= first else 0, a, z, d) for k, a, z, d in hits]
    return Result(start, lifts, first, period)


def tick(x, k):
    """Independent literal carry scan to replay an answer."""
    if not x & 1:
        return x // 2
    c, out = 2, 0
    for i in range(1, x.bit_length()+2):
        b = (x >> i) & 1
        out |= ((b+c) & 1) << (i-1)
        if b:
            c = 1 if i < k and c == 0 else 2
        else:
            c = max(c-1, 0)
    return out


def replay(word, lift, j=0):
    x = start = lift.seed(j)
    k = lift.k + lift.stride*j
    for i, b in enumerate(word):
        assert x > 0 and x % 2 == int(b) and (i == 0 or x != start)
        x = tick(x, k)
    assert x == start


def words(p):
    """One representative per primitive rotation class, starting with 1."""
    for m in range(1, 1 << p, 2):
        word = format(m, f'0{p}b')[::-1]
        if all(word[::-1] < (word[i:] + word[:i])[::-1] for i in range(1, p)):
            yield word


def census(limit, full):
    print("period odds eligible recurring isolated_only never phases")
    for p in range(2, limit+1):
        rows = {}
        for word in words(p):
            s = word.count('1')
            if p > 2*s or 3**s >= 1 << p:
                continue
            r = classify(word)
            if full:
                assert classify(word, fast=False) == r
                for hit in r.lifts:
                    replay(word, hit)
            a = rows.setdefault(s, [0]*5)
            a[0] += 1
            a[1 if r.recurring else 2 if r.lifts else 3] += 1
            a[4] += len(r.recurring)
        for s in sorted(rows):
            print(p, s, *rows[s], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--word')
    mode.add_argument('--rational', type=Fraction)
    mode.add_argument('--census', type=int)
    parser.add_argument('--limit', type=int, default=1000)
    parser.add_argument('--full', action='store_true',
                        help="check by state repetition without using the width theorem, and replay hits")
    args = parser.parse_args()
    if args.census is not None:
        census(args.census, args.full)
        return
    word = args.word or rational_word(args.rational, args.limit)
    result = classify(word)
    if args.full:
        raw = classify(word, fast=False)
        assert raw.lifts == result.lifts
        for lift in result.lifts:
            replay(word, lift)
    print(f"word {word}   rational point {result.start}")
    if result.period:
        print(f"ordinary columns repeat from k={result.first} with period {result.period}")
    for lift in result.lifts:
        print(lift)
    if not result.recurring:
        print("No infinite progression.")


if __name__ == '__main__':
    main()
