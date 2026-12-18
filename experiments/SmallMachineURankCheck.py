"""Decide R(U(x)) < R(x) for every x > 1 by finite-state reachability.

See notes/five-state-progress.md for the rank, the marker lemma, and the
separate well-foundedness argument. Each column here is a pair of bits.
All fields in the search states have fixed finite domains. No width cap.
"""
from collections import deque
from itertools import product
from typing import NamedTuple


class Side(NamedTuple):
    mask: int = 0        # which of the two physical parities have occurred
    last: int = 0        # parity of the last lit wire, encoded as 1 or 2
    pending: bool = False  # first pair occupied, awaiting next occupied pair


class Compare(NamedTuple):
    first: bool = True
    left: Side = Side()
    right: Side = Side()
    marker: int = 0
    width: int = 0
    iota: int = 0


def event(old, a, b):
    """Compare the last positions where the left/right event occurred."""
    return int(a) - int(b) if a or b else old


def compare_step(c, a, b):
    """One synchronous transition on digits a,b in {0,1,2,3}, low pair first."""
    u, v, p = c.left, c.right, c.marker
    for bit in (1, 2):  # low wire first, including when both are lit
        left, right = bool(a & bit), bool(b & bit)
        p = event(p, left and u.last != bit, right and v.last != bit)
        if left:
            u = u._replace(last=bit)
        if right:
            v = v._replace(last=bit)
    w = event(c.width, a != 0, b != 0)
    i = event(c.iota, u.pending and a != 0, v.pending and b != 0)

    def update(side, digit):
        pending = digit != 0 if c.first else side.pending and digit == 0
        return Side(side.mask | digit, side.last, pending)

    return Compare(False, update(u, a), update(v, b), p, w, i)


def compare_end(c):
    """Sign of R(left) compared with R(right) for two positive inputs."""
    a, b = c.left.mask, c.right.mask
    if not a or not b:
        raise ValueError("rank comparison requires positive words")
    if a == b == 3:
        return c.marker
    if a == 3 or b == 3:
        return 1 if a == 3 else -1
    return c.width or c.iota or a - b


def emit(carry, bit):
    # -1 denotes the even branch, which copies the remaining input.
    if carry == -1:
        return bit, -1
    return (carry + bit) % 2, 2 if bit else max(0, carry - 1)


class State(NamedTuple):
    compare: Compare
    low: int     # x[2i] has already been read
    carry: int
    above_one: bool


def advance(s, u, v):
    # Read x[2i+1] and x[2i+2], producing output pair i.
    lo, carry = emit(s.carry, u)
    hi, carry = emit(carry, v)
    cmp = compare_step(s.compare, s.low + 2*u, lo + 2*hi)
    return State(cmp, v, carry, s.above_one or bool(u or v))


def check():
    roots = (State(Compare(), 0, -1, False), State(Compare(), 1, 2, False))
    queue = deque(roots)
    # Parent labels serve only to reconstruct a counterexample.
    parents = dict.fromkeys(roots)
    ends = edges = 0
    while queue:
        s = queue.popleft()
        if s.above_one and s.low == 0 and s.carry in (-1, 0):
            # Stopping with a zero tail now fixes the two represented words.
            ends += 1
            if compare_end(s.compare) <= 0:
                x = s.low
                while parents[s] is not None:
                    s, u = parents[s]
                    x = 4*x + 2*u + s.low
                raise AssertionError(f"rank failure on seed {x}")
        for u, v in product((0, 1), repeat=2):
            t = advance(s, u, v)
            edges += 1
            if t not in parents:
                parents[t] = (s, u)
                queue.append(t)
    if not ends:
        raise AssertionError("no completed comparisons")
    print(f"{len(parents)} states, {edges} edges, {ends} completed states, 0 failures")


if __name__ == "__main__":
    check()
