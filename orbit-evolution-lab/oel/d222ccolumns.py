"""Check one implication on every integer using the reachable scanner columns.

A state tuple of length m represents m cascaded ticks after reading n >= m
input bits. One input column first traverses all active scans, starting
another scan until all m are active. Each scan drops its first output.
"""
from dataclasses import dataclass

from . import scanner


LIMIT = 131072


class Limit(Exception):
    pass


def advance(table, states, b, grow):
    out = []
    for q in states:
        q, b = table[2*q+b]
        out.append(q)
    if grow:
        out.append(table[b][0])
    return tuple(out)


def scan(table, q, x):
    """Full scan from state q, without low-bit deletion."""
    y = 0
    for i in range(x.bit_length()+2):
        q, b = table[2*q+(x & 1)]
        y |= b << i
        x >>= 1
    return y


def comparisons(table, x, n, m):
    """Independent masks for the m+1 observations on an actual orbit."""
    word = 0
    for i in range(m+1):
        loss = min(3, max(0, x.bit_length()-n))
        word |= ((1 << loss)-1) << (3*i)
        if i != m:
            x = scanner.tick(table, x)
    return word


def signature(table, states, memo):
    """Compress joint violations, preserving correlations among all cuts.

    At cut n the unread value after i ticks is F^i(x) div 2^(n-i).
    The first i states acting on zero give just this value. There are
    three tests per position. A 1 is failure, including on the last row.
    """
    value = mask = 0
    for i, q in enumerate(states, 1):
        if value not in memo[q]:
            memo[q][value] = scan(table, q, value)
        value = memo[q][value]
        loss = min(3, max(0, value.bit_length()-i))
        mask |= ((1 << loss)-1) << (3*i)
    return mask


@dataclass
class Layer:
    depth: int
    count: int
    # One representative (x,n) for each distinct failure signature.
    signatures: dict

    def counterexample(self, premise, conclusion):
        for marks, pair in self.signatures.items():
            if not marks & premise and marks & conclusion:
                return pair
        return None


def layers(table, maximum, limit=LIMIT):
    """Exact closure. Never complete a check from a truncated frontier."""
    start = {(): 0}
    for m in range(1, maximum+1):
        incoming = {}
        for s, x in start.items():
            for b in (0, 1):
                child = advance(table, s, b, True)
                incoming.setdefault(child, x | (b << (m-1)))
                if len(incoming) > limit:
                    raise Limit
        start = incoming
        todo = [(s, x, m) for s, x in start.items()]
        seen = set(start)
        memo = [{}, {}, {}]
        signatures = {}
        for s, x, n in todo:
            marks = signature(table, s, memo)
            signatures.setdefault(marks, (x, n))
            for b in (0, 1):
                child = advance(table, s, b, False)
                if child not in seen:
                    if len(seen) >= limit:
                        raise Limit
                    seen.add(child)
                    todo.append((child, x | (b << n), n+1))
        yield Layer(m, len(seen), signatures)
