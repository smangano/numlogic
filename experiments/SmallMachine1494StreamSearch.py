"""Can a small k-uniform substitution generate the 1494 terminal digits?

Run with python3 -B experiments/SmallMachine1494StreamSearch.py.

The visible word is E=e1,e2,... or 1E (extra initial 1). A hidden fixed
point h begins in state 0 with h[kn+d]=table[h[n],d]. Each state maps to
one visible bit. Only reachable states count. Name states in order of
first use in h, so each new transition targets an old state or the next
unused state with either color. Expanding h from left to right first
uses table entries in row-major order, since the first occurrence of a
letter produces its whole k-letter image before any later letter does.

Prune with the exact trie of length-25 terminal prefixes. Complete any
unseen entries of each surviving table, then check necessary conditions
on the successive streams. Test remaining candidates for a forbidden
repeated block using SmallMachine1494Branch.node_blocks. No inference
of eventual periodicity is needed. Counts are tables modulo renaming,
not distinct visible sequences. Surviving finitely many checks would
not prove closure.
"""
from collections import Counter
from functools import lru_cache

from SmallMachine1494RecordTree import normalized, reachable
from SmallMachine1494Tiles import triangle

DEPTH = 25
LIMIT = 640
BUDGETS = ((2, 8), (3, 5))
BITS = (b'\x00', b'\x01')
# (k, extra initial one) -> (boundary, phase, repeat, latest stream
# failure, latest rejection across both tests). The repeat check is
# applied only to candidates still unresolved after the stream test.
EXPECTED = {
    (2, 0): (123611, 135897, 29, 126, 559),
    (2, 1): (57069, 13003, 1, 77, 161),
    (3, 0): (760, 1871, 0, 66, 66),
    (3, 1): (4594, 5018, 0, 84, 84),
}


def terminal_words():
    return {bytes(row[0] % 2 for row in triangle(w)[1:])
            for w in reachable(DEPTH) if normalized(w)}


@lru_cache(maxsize=65536)
def failure(row):
    """Return the first bad row for this finite prefix or None.

    In each row the state at i counts ones starting at i+1 modulo three.
    A zero resets the counter while reading backwards. Entries beginning
    at the last known zero could depend on future bits, so discard them.
    """
    j = 0
    while True:
        stop = row.rfind(BITS[0])
        if stop <= 0:
            return None
        out = bytearray(stop)
        q = 0
        for i in range(stop-1, -1, -1):
            q = (q+1) % 3 if row[i+1] else 0
            out[i] = row[i] ^ (q != 0)
        if out[0]:
            return j, 'boundary'
        if (q == 1) != (j == 0):
            return j, 'phase'
        row = bytes(out[1:])
        j += 1


def tables(k, budget, extra, words, stats):
    """Enumerate precisely the complete canonical tables passing the trie."""
    start = BITS[1]*extra
    trie = {start+w[:i] for w in words for i in range(1, DEPTH+1)}
    colors = bytearray([1])
    table = bytearray([0])  # fixed point starts with its own first letter
    hidden = bytearray([0])

    def extend():
        if len(table) == k*len(colors):
            yield bytes(colors), bytes(table), bytes(hidden)
            return
        for s in range(len(colors)):
            table.append(s)
            yield from extend()
            table.pop()
        if len(colors) < budget:
            table.append(len(colors))
            for b in (0, 1):
                colors.append(b)
                yield from extend()
                colors.pop()
            table.pop()

    def visit(prefix):
        pos = len(prefix)
        if pos == DEPTH+extra:
            stats['prefix'] += 1
            yield from extend()
            return
        index = k*hidden[pos // k] + pos % k
        assert index <= len(table)
        if index < len(table):
            choices = (table[index],)
        else:
            choices = range(min(len(colors)+1, budget))
        for s in choices:
            fresh = s == len(colors)
            for b in ((0, 1) if fresh else (colors[s],)):
                following = prefix+BITS[b]
                if following not in trie:
                    stats['pruned'] += 1
                    continue
                update = index == len(table)
                if update:
                    table.append(s)
                if fresh:
                    colors.append(b)
                hidden.append(s)
                yield from visit(following)
                hidden.pop()
                if fresh:
                    colors.pop()
                if update:
                    table.pop()

    yield from visit(BITS[1])


def block_failure(prefix):
    """Check finite repetitions in the high part 1 E[0:n] of a record.

    At depth n that string is exactly the binary value of the node.
    For a nonzero m-bit block, 3 dividing m, the number of consecutive
    copies below d high bits must be less than d+m. Stop at the first
    explicitly forbidden prefix. d includes the initial high one.
    """
    limit = len(prefix)
    first = None
    m = 3
    while m*(m+1) <= limit:
        d = 1
        while (end := d-1+m*(d+m)) <= limit:
            block = prefix[d-1:d-1+m]
            if any(block) and prefix[d-1:end] == block*(d+m):
                first = end, ('block', d, m, d+m)
                limit = end-1
                break
            d += 1
        m += 3
    return first


def first_failure(k, colors, table, initial, extra):
    """Return the first stream failure, or try the independent block test."""
    hidden = bytearray(initial)
    prefix = bytes(colors[i] for i in initial[extra:])
    for pos in range(len(initial), LIMIT+extra):
        s = table[k*hidden[pos // k]+pos % k]
        hidden.append(s)
        b = colors[s]
        prefix += BITS[b]
        # A one cannot move the last zero or determine any additional bit.
        if not b:
            bad = failure(prefix)
            if bad is not None:
                row, cause = bad
                return len(prefix), (cause, row)
    return block_failure(prefix) or (LIMIT, None)


def display(v):
    return ''.join(map(str, v))


def show_example(name, result):
    n, fail, colors, table = result
    k = len(table) // len(colors)
    images = ' '.join(display(table[i:i+k]) for i in range(0, len(table), k))
    print(f'  {name}: colors {display(colors)} images {images}')
    print('  E prefix length, failure (cause, row or d,m,copies):', n, fail)


def search(k, budget, extra, words):
    stats, by_size = Counter(), Counter()
    best = stream = None
    for colors, table, initial in tables(k, budget, extra, words, stats):
        by_size[len(colors)] += 1
        n, fail = first_failure(k, colors, table, initial, extra)
        stats[fail[0] if fail else 'survive'] += 1
        if fail and fail[0] in ('boundary', 'phase') and (stream is None or n > stream[0]):
            stream = n, fail, colors, table
        if best is None or n > best[0] or (n == best[0] and fail is None):
            best = n, fail, colors, table
    print(f'k={k}, budget={budget}, word={"1" if extra else ""}E')
    print(f'  rejected partial branches={stats["pruned"]}, '
          f'depth-{DEPTH} partial tables={stats["prefix"]}')
    print('  complete by hidden size:', dict(sorted(by_size.items())))
    print('  boundary, phase, repeated block, unresolved:', stats['boundary'],
          stats['phase'], stats['block'], stats['survive'])
    if stream:
        show_example('latest stream rejection', stream)
    if best and best != stream:
        show_example('latest rejection or survivor', best)
    return stats, stream, best


def main():
    words = terminal_words()
    if len(words) != 96 or any(failure(w) is not None for w in words):
        raise ValueError('unexpected terminal prefixes at depth 25')
    for k, budget in BUDGETS:
        for extra in (0, 1):
            stats, stream, best = search(k, budget, extra, words)
            result = (stats['boundary'], stats['phase'], stats['block'],
                      stream[0] if stream else 0, best[0] if best else 0)
            if stats['survive'] or result != EXPECTED[k, extra]:
                raise ValueError('unexpected search result')


if __name__ == '__main__':
    main()
