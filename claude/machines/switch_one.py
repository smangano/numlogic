"""Check the one-odd-input reduction in notes/switch-one.md.

Run python3 -B claude/machines/switch_one.py. No third-party packages.
The all-width argument uses outward interval bounds, integer congruences
and bounded continuations through at most ten pairs. This is a computer-
assisted proof. The checker is separate from the Lean kernel.
"""
from fractions import Fraction as F
from typing import NamedTuple

# For k >= 12, 0 < 1/Q <= EPS. The variables in intervals are divided by Q.
EPS = F(1, 4096)
ZERO, ONE = F(0), F(1)
# A representative exponent, large enough that it stays nonnegative when
# two successive positions are removed from the window at each step.
BASE = 64
# All branches read at most 20 delayed bits.
PRECISION = 2**20


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


class State(NamedTuple):
    lo: F
    hi: F
    s: int  # odd count in k ticks, modulo the order of 3
    h: int  # T^k(x), modulo the power of two needed below


def images(state, p, q, a):
    """Enclose every possible image for this control, separating wraps.

    p, q are the two actual input parities. b, u are the two parities
    appearing k ticks later. They agree for every member of a wrap case.
    """
    lo, hi, s, h = state
    raw_lo = (3**p*lo+a)/2
    raw_hi = (3**p*hi+a+p*EPS)/2
    for c in (0, 1):
        mid_lo = max(ZERO, raw_lo-c)
        mid_hi = min(ONE, raw_hi-c)
        if mid_lo >= 1 or mid_hi < 0:
            continue
        v = h + pow(3, s-p, PRECISION)*(a-2*c)
        b = v % 2
        for w in (0, 1):
            end_lo = max(ZERO, 3**q*mid_lo/2-w)
            end_hi = min(ONE, (3**q*mid_hi+q*EPS)/2-w)
            if end_lo >= 1 or end_hi < 0:
                continue
            z = T(v) - 2*w*pow(3, s+b-p-q, PRECISION)
            u = z % 2
            yield State(end_lo, end_hi, s-p-q+b+u, T(z)), b, u


def maybe_forced(state, p):
    return p and 3*state.hi+EPS >= 2


def necessary(state, pairs, odd, ones=0, matched=0, previous=1):
    """Can a minimum of two still be possible under the cap of three?

    Each certainly legal control must admit a possible wrap case that
    exceeds the cap or passes all further tests. For even width the
    unknown first feeder is provisionally treated as a one. During an
    extension we test it again with its known value.
    """
    if not pairs:
        return matched >= 2
    p, q = pairs[0]
    n = len(pairs)
    for a in range(int(maybe_forced(state, p)), 2):
        if not odd and n == 1:
            # No second parity is needed on this final pair.
            b = (state.h+a) % 2
            if ones+b <= 3 and matched+b*previous < 2:
                return False
            continue
        for nxt, b, u in images(state, p, q, a):
            if odd:
                # Remaining original q's plus the new forced flag.
                old = int(n > 3)+int(n > 2)
                flag = int(n in (2, 3) and maybe_forced(nxt, 1))
                extra = b*u
            else:
                # Remaining original p's. No flag in the window.
                old, flag = int(n > 2)+int(n > 1), 0
                extra = b*previous
            if old+flag+ones+b > 3:
                break
            if necessary(nxt, pairs[1:], odd, ones+b, matched+extra, u):
                break
        else:
            return False
    return True


def earlier(lo, hi, odd, first, q):
    """Possible preceding intervals when the next entrance is in [lo,hi].

    'first' denotes the pair just before the forced doublet. At odd
    width a preceding even middle bounds the start by Q/2.
    """
    maximum = F(1, 2) if odd else ONE
    for p in range(1+int(odd)):
        for a in (0, 1):
            for c in (0, 1):
                for w in (0, 1):
                    # 4y = 3^q (3^p x + a - 2c) - 4w + (3^q p + q)/Q
                    constant = 3**q*(a-2*c)-4*w
                    slope = 3**(p+q)
                    lower = max(ZERO, (4*lo-constant-(3**q*p+q)*EPS)/slope)
                    upper = min(maximum, (4*hi-constant)/slope)
                    if lower > upper or lower >= maximum:
                        continue
                    # Pure interval subdivision, no values are removed.
                    points = [lower, *(t for t in (F(1, 3), F(25, 27))
                                       if first and lower < t < upper), upper]
                    for l, r in zip(points, points[1:]):
                        yield l, r, p, q, a, c, w


def initial(odd):
    # The forced pair starts at Y and the following start is also forced.
    # Consequently (2-1/Q)/3 <= Y/Q < 7/9.
    for lo, hi, p, q, a, c, _ in earlier((2-EPS)/3, F(7, 9), odd, True, 1):
        pairs = ((p, q), (1, 1), (1, 0))
        # Last q is 0 at odd k. At even k it is irrelevant.
        modulus = 2**(5+odd)
        for s in range(BASE, BASE+modulus//4):
            for h in range(modulus):
                # The rotating path appends b=0. At even k the delayed
                # middle feeds the next forced entrance, so u=1.
                v = h + pow(3, s-p, PRECISION)*(a-2*c)
                if v % 2 or (not odd and T(v) % 2 == 0):
                    continue
                yield State(lo, hi, s, h), pairs, (() if odd else (1,))


def extend(states, d, odd):
    modulus = 2**(2*d+3+odd)
    period = modulus//4
    for state, pairs, tail in states:
        lo, hi, s0, h0 = state
        for u in (0, 1):
            # This new delayed u precedes the old block's first delayed
            # b. At even width test the old block with this feeder fixed.
            if not odd and not necessary(state, pairs, False, previous=u):
                continue
            for q in ((0,) if odd else (0, 1)):
                for l, r, p, _, a, c, w in earlier(lo, hi, odd, False, q):
                    if (not p and c) or (not q and w):
                        continue
                    for lift in range(4):
                        # The rotating path has b=0 and odd-count update
                        # s0 = s - p - q + u modulo the preceding period.
                        s = BASE+(s0+p+q-u-BASE+lift*(period//4)) % period
                        adjust = w*pow(3, s-p-q, modulus)
                        h = ((4*h0-2*u)*pow(3, -u, modulus)+4*adjust
                             - pow(3, s-p, modulus)*(a-2*c)) % modulus
                        yield State(l, r, s, h), ((p, q),)+pairs, (u,)+tail


def consistent(states):
    """On the periodic even-width path each q block is the previous
    occurrence's delayed u block. Remove entries lacking either neighbor.
    """
    def middle(pairs):
        return tuple(q for p, q in pairs[:-2])

    while states:
        actual = {middle(pairs) for _, pairs, _ in states}
        delayed = {tail for _, _, tail in states}
        kept = [(s, pairs, tail) for s, pairs, tail in states
                if tail in actual and middle(pairs) in delayed]
        if len(kept) == len(states):
            break
        states = kept
    return states


def prove(odd):
    name = "odd" if odd else "even"
    states = []
    for d in range(1, (3 if odd else 8)+1):
        possible = list(initial(odd) if d == 1 else extend(states, d, odd))
        states = [(s, ps, u) for s, ps, u in possible if necessary(s, ps, odd)]
        count = len(states)
        if not odd:
            states = consistent(states)
        print(f"{name} width, depth {d}, {len(possible)} cases, "
              f"{count} after branching, {len(states)} survivors")
    if states:
        raise ArithmeticError("window with two ones has not been excluded")


def small(k):
    # Check every weight-two start reaches weight at most one inside
    # the induced subgraph on window weights at most three.
    Q = 1 << k
    back = {}
    seen = set()
    required = set()
    for x in range(Q):
        forced = x % 2 and 3*x+1 >= 2*Q
        y = x
        total = int(forced) if k % 2 else 0
        for i in range(k):
            if i % 2 == k % 2:
                total += y % 2
            y = T(y)
        if total > 3:
            continue
        if total <= 1:
            seen.add(x)
        if total == 2 or k == 6:
            required.add(x)
        for a in range(int(forced), 2):
            mid = (T(x)+a*(Q//2)) % Q
            back.setdefault(T(mid) % Q, []).append(x)
    queue = list(seen)
    for y in queue:
        for x in back.get(y, ()):
            if x not in seen:
                seen.add(x)
                queue.append(x)
    if not required <= seen:
        raise ArithmeticError(f"small width {k} failed")


if __name__ == "__main__":
    for k in range(5, 20):
        if k <= 11 or k % 2 == 0:
            small(k)
    print("Small widths pass by direct reverse reachability.")
    prove(False)
    prove(True)
