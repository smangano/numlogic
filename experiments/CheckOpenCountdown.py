"""Independent all-width checks for a proposed countdown reader.

Run with a JSON record {"code": ..., "dfa": ...} or a list of such records.
No learner, SAT solver, candidate-generation trace or width cutoff is used.
"""
import argparse
import json
from pathlib import Path

from CheckInductiveCountdown import ALPHABET, SYNTAX, reachable
from SmallMachineArithmetic import dec, require, zero_tail


TARGETS = {14252: (1, (2,)), 9450: (1, (2,)),
           13815: (3, (2, 13, 15)), 40374: (4, (1, 9, 10))}


def layout(rows, accept):
    """Require all initial words, including #, and forbid malformed words."""
    def edges(state):
        src, shape = state
        for i, a in enumerate(ALPHABET):
            yield a, (rows[src][i], SYNTAX[shape][i])

    for (src, shape), w in reachable((0, 0), edges):
        if shape == 2:
            require(src in accept, f"Missing initial word {w!r}")
        if src in accept:
            require(shape in (2, 3), f"Malformed word accepted {w!r}")


def productive(rows, accept, alphabet):
    """States from which some suffix over this alphabet reaches acceptance."""
    live = set(accept)
    while True:
        more = {q for q, row in enumerate(rows) if any(row[a] in live for a in alphabet)}
        if more <= live:
            return live
        live.update(more)


def advance(table, tail, rows, accept):
    """Check every accepted word with at least one bit before the marker."""
    live = productive(rows, accept, range(3))

    def edges(state):
        if state is None:
            # The first output is dropped, even for a one-bit low part.
            for b in range(2):
                yield str(b), (rows[0][b], table[0, b][0], 0, None)
            return
        src, q, dst, final = state
        if src not in live:
            return
        if final is None:
            marked = rows[dst][2]
            yield "#", (rows[src][2], q, marked, marked in accept)
        for b in range(2):
            r, out = table[q, b]
            nxt = rows[dst][out]
            # After # remember the decision at the latest emitted 1.
            # All intervening zeros are retained if another 1 follows.
            decision = nxt in accept if final is not None and out else final
            yield str(b), (rows[src][b], r, nxt, decision)

    for state, w in reachable(None, edges):
        if state is None:
            continue
        src, q, dst, final = state
        if src not in accept or final is None:
            continue
        # Layout guarantees canonical source endings. Read the exact raw
        # zero tail, which may be empty even if the last input bit was 1.
        extra = tail[q]
        if extra:
            while extra:
                dst = rows[dst][extra & 1]
                extra >>= 1
            final = dst in accept
        require(final, f"Successor rejected from {w!r}")


class Residual:
    """Check F^(c+d) = F^c for some single surviving d using integer quotients.

    After reading n low bits, a k-tick output has max(n-k,0) known low
    bits a_k, followed by the raw scans of the unseen high part using
    the first min(n,k) saved scanner states, then max(k-n,0) full ticks.
    For each d retain (a_c - a_{c+d}) / 2^max(n-c-d,0) while integral.
    This lies in [0,2^d). A nonintegral difference can never be repaired.
    """

    def __init__(self, table, tail, c, periods):
        self.table = table
        self.tail = tail
        self.c = c
        self.start = (), tuple((d, 0) for d in periods)

    def extend(self, state, b):
        if state is None:
            return None
        qs, differences = state
        n = len(qs)
        following, bits = [], []
        for q in qs:
            q, b = self.table[q, b]
            following.append(q)
            bits.append(b)
        kept = []
        for d, gap in differences:
            if n >= self.c:
                gap += bits[self.c - 1] << min(n - self.c, d)
            if n >= self.c + d:
                gap -= bits[self.c + d - 1]
                if gap % 2:
                    continue
                gap //= 2
            kept.append((d, gap))
        if not kept:
            return None
        # The next scan starts in state zero and discards its first output.
        # Once all needed scans are active, n can saturate at their count.
        limit = self.c + max(d for d, _ in kept)
        if n < limit:
            following.append(self.table[0, b][0])
        return tuple(following[:limit]), tuple(kept)

    def scan(self, q, value):
        """Raw scan from q of the integer followed by infinitely many zeros."""
        low = 0
        for j in range(value.bit_length()):
            q, bit = self.table[q, (value >> j) & 1]
            low |= bit << j
        return low | (self.tail[q] << value.bit_length())

    def returns(self, state):
        if state is None:
            return False
        qs, differences = state
        n = len(qs)
        # The unseen high part is now zero. Evaluate each saved residual
        # exactly, then apply any ticks whose first wire was not yet read.
        high = [0]
        for q in qs:
            high.append(self.scan(q, high[-1]))
        for _ in range(n, self.c + max(d for d, _ in differences)):
            high.append(self.scan(0, high[-1]) // 2)
        for d, gap in differences:
            shift = min(max(n - self.c, 0), d)
            if gap + (high[self.c] << shift) == high[self.c + d]:
                return True
        return False


def terminal(test, rows, accept):
    """Only bits may follow #. Layout already checked canonical endings."""
    live = productive(rows, accept, range(2))

    def edges(state):
        src, residual = state
        for b in range(2):
            nxt = rows[src][b]
            if nxt in live:
                yield str(b), (nxt, test.extend(residual, b))

    for (src, residual), w in reachable((rows[0][2], test.start), edges):
        if src in accept:
            require(test.returns(residual), f"No listed return for #{w}")


def check(code, dfa):
    require(type(code) is int and code in TARGETS, "Unknown target")
    rows, accept = dfa["rows"], dfa["accept"]
    require(isinstance(rows, list) and rows and isinstance(accept, list), "Expected DFA lists")
    require(all(isinstance(r, list) and len(r) == 3 for r in rows), "Expected 01# rows")
    require(all(type(q) is int and 0 <= q < len(rows) for r in rows + [accept] for q in r),
            "Invalid state number")
    accept = set(accept)
    table = dec(code, 3)
    tail = zero_tail(table)
    layout(rows, accept)
    advance(table, tail, rows, accept)
    terminal(Residual(table, tail, *TARGETS[code]), rows, accept)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json", type=Path)
    packet = json.loads(parser.parse_args().json.read_text())
    records = [packet] if isinstance(packet, dict) else packet
    require(isinstance(records, list) and records, "No records")
    for record in records:
        check(record["code"], record["dfa"])
        print(record["code"], "verified initial, syntax, successor and return at every width")
