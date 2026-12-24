"""Exact incomplete teacher for the known F^(n+3) = F^(n+1) statements.

The teacher receives a scanner, not a reference proof. Words are low-first
with # after the remaining low bits. Search witnesses by finite products.
"""
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from SmallMachineArithmetic import dec, prefix, zero_tail

ALPHABET = "01#"


@dataclass
class Reader:
    rows: list
    accept: list

    def run(self, w):
        q = 0
        for a in w:
            q = self.rows[q][ALPHABET.index(a)]
        return q in self.accept


def explore(start, moves):
    """One shortest word per reachable state. The word is not part of the key."""
    seen = {start}
    queue = deque([(start, "")])
    while queue:
        key, w = queue.popleft()
        yield key, w
        for sym, nxt in moves(key):
            if nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, w + sym))


def layout(reader):
    """Find an accepted malformed word or rejected initial configuration."""
    # Before # distinguish empty, last 0, last 1. After # distinguish
    # initial, canonical noninitial, redundant high zero, multiple markers.
    def moves(key):
        q, shape = key
        if shape in ("", "0", "1"):
            targets = ("0", "1", "initial" if shape != "0" else "valid")
        elif shape == "invalid":
            targets = ("invalid",) * 3
        else:
            targets = ("padded", "valid", "invalid")
        for a, dest, s in zip(ALPHABET, reader.rows[q], targets):
            yield a, (dest, s)

    for (q, shape), w in explore((0, ""), moves):
        if shape == "initial" and q not in reader.accept:
            return w
        if shape not in ("initial", "valid") and q in reader.accept:
            return w
    return None


def encode(i, y):
    bits = (format(y, "b")[::-1] if y else "").ljust(i, "0")
    return bits[:i] + "#" + bits[i:]


class Teacher:
    def __init__(self, code):
        self.table = dec(code, 3)
        self.tail = zero_tail(self.table)

    def tick(self, x):
        n = max(1, x.bit_length())
        q, low = prefix(self.table, n, x)
        return low + (self.tail[q] << (n - 1))

    @lru_cache(None)
    def query(self, w):
        """Return (forced label or None, one-step implication target or None)."""
        lo, mark, hi = w.partition("#")
        if not mark or "#" in hi or hi.endswith("0"):
            return False, None
        y = int((lo + hi)[::-1] or "0", 2)
        label = True if len(lo) == y.bit_length() else None
        if lo:
            return label, encode(len(lo) - 1, self.tick(y))
        z = self.tick(y)
        if self.tick(self.tick(z)) != z:
            if label:
                raise ValueError("Initial zero violates the terminal test")
            return False, None
        return label, None

    @lru_cache(None)
    def pipe(self, state, b):
        """Stream three ticks. The first and third streams differ in delay by two."""
        if state is None:  # permanent difference
            return None
        active, fifo = state
        nxt = []
        for j, q in enumerate(active):
            q, b = self.table[q, b]
            nxt.append(q)
            if j == 0 and len(active) >= 2:
                fifo += (b,)
        # On wires 0, 1, 2 the newest stage's output is discarded.
        if len(fifo) == 3:
            if fifo[0] != b:
                return None
            fifo = fifo[1:]
        if len(active) < 3:
            nxt.append(0)
        return tuple(nxt), fifo

    @lru_cache(None)
    def fails_on_zeros(self, state):
        seen = set()
        while state is not None and state not in seen:
            seen.add(state)
            state = self.pipe(state, 0)
        return state is None

    def terminal(self, reader):
        def moves(key):
            q, state, _ = key
            for b in (0, 1):
                yield str(b), (reader.rows[q][b], self.pipe(state, b), b == 1)

        start = (reader.rows[0][2], ((0,), ()), True)
        for (q, state, legal), w in explore(start, moves):
            if legal and q in reader.accept and self.fails_on_zeros(state):
                return "#" + w
        return None

    def advance(self, reader):
        """Check H(i,y) => H(i-1,F(y)) on every legal word with i > 0."""
        def moves(key):
            src, scan, out, last, legal = key
            # First wire is dropped. All later bits before # are mandatory.
            for b in (0, 1):
                t, bit = self.table[scan, b]
                dst = 0 if out is None else reader.rows[out][bit]
                snap = dst if last is not None and bit else last
                yield str(b), (reader.rows[src][b], t, dst, snap, b == 1)
            if out is not None and last is None:
                marked = reader.rows[out][2]
                yield "#", (reader.rows[src][2], scan, marked, marked, True)

        for (src, scan, out, last, legal), w in explore((0, 0, None, None, False), moves):
            if last is None or not legal or src not in reader.accept:
                continue
            # Snapshot after last high 1 trims redundant zeros only above #.
            tail = self.tail[scan]
            while tail:
                out = reader.rows[out][tail & 1]
                if tail & 1:
                    last = out
                tail >>= 1
            if last not in reader.accept:
                return w, self.query(w)[1]
        return None

    def validate(self, reader):
        """Return a simple counterexample, an implication pair, or None."""
        w = layout(reader)
        if w is None:
            w = self.terminal(reader)
        if w is not None:
            label, _ = self.query(w)
            if label is None or reader.run(w) == label:
                raise ValueError("Product and direct label disagree")
            return (w,)
        edge = self.advance(reader)
        if edge and (not reader.run(edge[0]) or reader.run(edge[1])):
            raise ValueError("Product and direct edge disagree")
        return edge
