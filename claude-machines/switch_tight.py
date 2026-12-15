"""Why nine pairs are necessary for positive loops in the low pair graph.

    python3 -B claude-machines/switch_tight.py
    python3 -B claude-machines/switch_tight.py --search

The default verifies all 34,902 positive-weight parity words with at most
eight pairs and one nine-pair witness, for every k = FIRST + t * PERIOD,
t >= 0. The optional search also recovers the first such k >= 5.

Criterion. Let Q = 2^k. At tick i the low residue x_i has parity p_i.
The control a_i is 0 or 1 at a pair start and must be 0 on a second tick.
For some integer z_i the graph requires

    2 x_{i+1} = 3^p_i x_i + p_i + (a_i - 2 z_i) Q.

For n pairs with s odd ticks, compose all 2n equations starting at i.
Writing B_i for the constant from the ordinary shortcut rule yields

    (4^n - 3^s) x_i = B_i mod Q.

Put D = abs(4^n - 3^s) and b_i = sign(4^n - 3^s) B_i. Rotating gives
2 b_{i+1} = 3^p_i b_i + p_i D. Since D is odd, the low residue is
uniquely determined by D x_i = h_i Q + b_i and 0 <= x_i < Q.

Substitution gives 2 h_{i+1} = 3^p_i h_i + (a_i - 2 z_i) D. Thus
a_i = h_i mod 2. Conversely, choosing this bit gives an integer z_i
because 2 h_{i+1} - 3^p_i h_i is divisible by D and D is odd. Also
x_i mod 2 = b_i mod 2 = p_i. It suffices to test the second-tick
restriction and the first-tick guard.

When Q > 3 abs(b_i) + D, h_i = -b_i / Q mod D in [0,D) for b_i > 0
and in (0,D] for b_i < 0. For odd x_i the guard compares

    (3 h_i - 2 D) Q + 3 b_i + D

with zero. The coefficient is nonzero since 3 does not divide D, and
Q dominates the constant. All tests then depend only on 2^k mod D.
These are loops somewhere in the graph. Reachability from 0 is separate.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import count, product
from math import gcd, lcm
import sys

FIRST = 1_744_190_793
PERIOD = 219480557231559275417808096352209660949200
WITNESS = tuple(map(int, "001011111010110111"))


def point(word):
    """Signed numerator and positive denominator, without cancellation."""
    den = (1 << len(word)) - 3 ** sum(word)
    b = 0
    for j, odd in enumerate(word):
        if odd:
            b = 3*b + (1 << j)
    return (b if den > 0 else -b), abs(den)


def obstruction(word):
    """Test the entire progression, recomputing each rotation directly."""
    _, d = point(word)
    if pow(2, PERIOD, d) != 1 or d % 3 == 0:
        raise ArithmeticError("bad period or denominator")
    inverse = pow(2, -FIRST, d)
    for i, p in enumerate(word):
        b, _ = point(word[i:] + word[:i])
        if (3*abs(b) + d).bit_length() > FIRST:
            raise ArithmeticError("width too small")
        h = (-b * inverse) % d
        if b < 0 and h == 0:
            h = d
        if i % 2 and h % 2:
            return "second tick"
        if i % 2 == 0 and p and h % 2 == 0 and 3*h > 2*d:
            return "guard"
    return None


def verify():
    total = 0
    for n in range(1, 9):
        counts = Counter()
        for w in product((0, 1), repeat=2*n):
            if sum(w) <= n:
                continue
            failure = obstruction(w)
            if failure is None:
                raise ArithmeticError(f"surviving word {w}")
            counts[failure] += 1
        print(f"{n} pairs, {counts['second tick']} second tick, {counts['guard']} guard")
        total += sum(counts.values())
    if len(WITNESS) != 18 or sum(WITNESS) <= 9 or obstruction(WITNESS):
        raise ArithmeticError("bad nine-pair witness")
    print(f"Rejected all {total} words. Verified a positive nine-pair loop "
          f"at every k = {FIRST} + {PERIOD} t for t >= 0.")


# Optional discovery. The exhaustive verification above uses no search data.
def literal(word, k):
    """Replay the forced controls with small, explicit low residues."""
    q = 1 << k
    b, d = point(word)
    x = start = b * pow(d, -1, q) % q
    for i, p in enumerate(word):
        if x % 2 != p:
            return False
        a = ((d*x - b)//q) % 2
        if i % 2 and a or i % 2 == 0 and p and not a and 3*x + 1 >= 2*q:
            return False
        x = (((1 + 2*p)*x + p + q*a)//2) % q
        b = ((1 + 2*p)*b + p*d)//2
    return x == start


@lru_cache(None)
def order(d):
    m, x = 1, 2 % d
    while x != 1:
        x = 2*x % d
        m += 1
    return m


def passes(h, d, word):
    """Same two tests using 2 h_{i+1} = 3^p_i h_i mod d."""
    for j, p in enumerate(word):
        if j % 2 and h % 2:
            return False
        if j % 2 == 0 and p and h % 2 == 0 and 3*h > 2*d:
            return False
        h = (h*(1 + 2*p) + (h % 2)*d)//2
        if h > d:
            h -= d
    return True


def discover():
    # It suffices to exhibit some short witness for each smaller k.
    # Try only words strictly first among rotations by whole pairs.
    words = [w for n in range(1, 9) for w in product((0, 1), repeat=2*n)
             if sum(w) > n and all(w < w[i:]+w[:i] for i in range(2, 2*n, 2))]
    # B_i <= sum_j 2^j 3^(15-j) < 3^16 and D < 3^16, so 28 bits suffice.
    for k in range(5, 28):
        if not any(literal(w, k) for w in words):
            raise ArithmeticError(f"missing small witness at {k}")

    # Cancel the common divisor. It divides every rotated numerator
    # by the rotation identity. With d > 1 the reduced h is never zero.
    groups = defaultdict(lambda: defaultdict(list))
    for w in words:
        b, d = point(w)
        g = gcd(b, d)
        b, d = b//g, d//g
        if d > 1:
            groups[order(d)][d].append((-b % d, w))

    @lru_cache(None)
    def covered(m, r):
        for d, rows in groups[m].items():
            u = pow(2, -r, d)
            if any(passes(h*u % d, d, w) for h, w in rows):
                return True
        return False

    # Lift the remaining classes to successive least common multiples.
    # The memory limit only changes when the search switches to streaming.
    modulus, residues = 1, [0]
    todo = {m for m in groups if any(covered(m, r) for r in range(m))}
    while todo:
        m = min(todo, key=lambda m: (lcm(modulus, m), m))
        new = lcm(modulus, m)
        if new//modulus * len(residues) > 500_000:
            break
        todo.remove(m)
        residues = [t+r for t in range(0, new, modulus) for r in residues
                    if not covered(m, (t+r) % m)]
        modulus = new
        if not residues:
            raise ArithmeticError("no classes left")
    print(f"{len(residues)} classes remain modulo {modulus}.")
    rest = sorted(todo)
    for t in count(0, modulus):
        for r in residues:
            k = t + r
            if k >= 28 and not any(covered(m, k % m) for m in rest):
                return k


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--search"]):
        raise SystemExit("Use python3 -B claude-machines/switch_tight.py [--search]")
    verify()
    if sys.argv[1:]:
        first = discover()
        if first != FIRST:
            raise ArithmeticError(f"unexpected uncovered width {first}")
        print(f"The first width >= 5 needing nine pairs is {first}.")
