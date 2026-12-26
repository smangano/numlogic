"""Infer radius-one replacements from the 1494 terminal-bit prefixes.

Run with python3 -B experiments/SmallMachine1494NeighborSearch.py.

S is E or 1E. Its nine possible contexts, in order, are #11 at the
initial position and 000 through 111 at positive positions. The other
initial contexts cannot occur. Each image has length 1 through 4.

After m centers we have used m+1 input bits. Once the m outputs total
at least m+2 bits, S is generated from its first m+1 bits, because every
remaining image adds at least one bit. Require this by m = 24. This
includes the special case of an initial image of length 3 or 4. Later
growth and fixed points that never get ahead are outside the test.

Factor each exact target prefix S[:25+extra] into the context images,
allowing a last image crossing the prefix boundary. Decide each context
only when encountered. At a rejection multiply by the number of free
completions on unseen contexts. Counts are (table, target prefix) pairs.
Distinct images on unused contexts count separately. The prefix selects
the seed, so a table with several fixed points can appear multiple times.
"""
from collections import Counter
from itertools import product

from SmallMachine1494StreamSearch import (
    BITS, LIMIT, block_failure, display, failure, terminal_words,
)

BOUND = 4
CENTERS = 24
# Prefix assignments, weighted pairs, pairs with initial image length ≥3,
# pairs with a strict lead by four centers, boundary, phase, block.
EXPECTED = {
    0: (106059, 55351987, 45230186, 55341393, 39917978, 15433441, 568),
    1: (101242, 28470028, 22826263, 28465823, 20972247, 7497579, 202),
}
LATEST = {
    0: (113, 94, 520),
    1: (110, 98, 481),
}
IMAGES = [bytes(v) for m in range(1, BOUND+1) for v in product(range(2), repeat=m)]


def context(word, i):
    if not i:
        return 0
    return 1 + 4*word[i-1] + 2*word[i] + word[i+1]


def replay(example, extra):
    """Recheck a witness using parallel expansion of complete neighborhoods."""
    n, reason, lead, rule, prefix = example
    word = prefix[:lead+1]
    while len(word) < LIMIT+extra:
        expansion = b''.join(rule[context(word, i)] for i in range(len(word)-1))
        if not expansion.startswith(word) or len(expansion) <= len(word):
            raise ValueError('seed does not generate strictly growing prefixes')
        word = expansion
    if not word.startswith(prefix):
        raise ValueError('fixed point missed the original prefix')
    bits = word[extra:LIMIT+extra]
    if reason[0] == 'block':
        if failure(bits) or block_failure(bits) != (n, reason):
            raise ValueError('repeated block replay failed')
    elif reason[0] in ('boundary', 'phase'):
        if failure(bits[:n-1]) or failure(bits[:n]) != (reason[1], reason[0]):
            raise ValueError('stream rejection replay failed')


def search(words, extra):
    table = [None]*9
    stats = Counter()
    best = {}

    def finish(n, reason, lead):
        weight = len(IMAGES)**table.count(None)
        stats['leaves'] += 1
        stats['lead', lead] += weight
        stats[reason[0]] += weight
        category = 'immediate' if lead == 1 else 'delayed'
        kind = 'stream' if reason[0] in ('phase', 'boundary') else reason[0]
        key = category, kind
        if key not in best or n > best[key][0]:
            best[key] = n, reason, lead, tuple(table), target

    def extend(word, i, lead, image):
        # Centers strictly before i have been read. Append the rest of
        # their output, including any suffix of the crossing image.
        while True:
            for bit in image[:LIMIT+extra-len(word)]:
                word += BITS[bit]
                # Only a new zero can force additional decoded bits.
                if not bit:
                    bad = failure(word[extra:])
                    if bad:
                        j, cause = bad
                        finish(len(word)-extra, (cause, j), lead)
                        return
            if len(word) == LIMIT+extra:
                n, reason = block_failure(word[extra:]) or (LIMIT, ('survive',))
                finish(n, reason, lead)
                return
            assert len(word) >= i+2
            key = context(word, i)
            i += 1
            if table[key] is None:
                for image in IMAGES:
                    table[key] = image
                    extend(word, i, lead, image)
                table[key] = None
                return
            image = table[key]

    def infer(i, pos, lead):
        # First i centers have emitted pos bits, matching target up to
        # min(pos,len(target)). A lead of two must arise by center 24.
        if lead is None:
            if pos >= i+2:
                lead = i
            elif i >= CENTERS:
                return
        if pos >= len(target):
            stats['partial'] += 1
            stats['pairs'] += len(IMAGES)**table.count(None)
            excess = pos-len(target)
            suffix = table[context(target, i-1)][-excess:] if excess else b''
            extend(target, i, lead, suffix)
            return
        key = context(target, i)
        known = table[key]
        if known is not None:
            if target.startswith(known, pos) or known.startswith(target[pos:]):
                infer(i+1, pos+len(known), lead)
            return
        rest = len(target)-pos
        for m in range(1, min(rest, BOUND)+1):
            table[key] = target[pos:pos+m]
            infer(i+1, pos+m, lead)
        for m in range(1, BOUND-rest+1):
            for v in product(range(2), repeat=m):
                table[key] = target[pos:]+bytes(v)
                infer(i+1, len(target)+m, lead)
        table[key] = None

    for e in sorted(words):
        target = BITS[1]*extra+e
        assert target.startswith(BITS[1]*2) and len(target) >= CENTERS+1
        infer(0, 0, None)
    if stats['pairs'] != sum(stats['lead', i] for i in range(1, CENTERS+1)):
        raise ValueError('incomplete accounting or underdetermined seed')
    print(f'word={"1" if extra else ""}E')
    print('  partial prefix assignments, rejection leaves:', stats['partial'], stats['leaves'])
    print('  compatible pairs, first image length >= 3, lead by four centers:',
          stats['pairs'], stats['lead', 1], sum(stats['lead', i] for i in range(1, 5)))
    print('  boundary, phase, repeated block, unresolved:', stats['boundary'],
          stats['phase'], stats['block'], stats['survive'])
    for key, (n, reason, lead, rule, prefix) in sorted(best.items()):
        replay(best[key], extra)
        print('  latest', *key, n, reason, 'seed', display(prefix[:lead+1]),
              'images', ' '.join(display(v) if v else '-' for v in rule))
    return stats, best


def main():
    words = terminal_words()
    if len(words) != 96 or any(failure(w) is not None for w in words):
        raise ValueError('unexpected terminal prefixes at depth 25')
    for extra in (0, 1):
        stats, best = search(words, extra)
        totals = (stats['partial'], stats['pairs'], stats['lead', 1],
                  sum(stats['lead', i] for i in range(1, 5)), stats['boundary'],
                  stats['phase'], stats['block'])
        latest = (best['immediate', 'stream'][0], best['delayed', 'stream'][0],
                  best['delayed', 'block'][0])
        if stats['survive'] or totals != EXPECTED[extra] or latest != LATEST[extra]:
            raise ValueError('unexpected neighbor search result')


if __name__ == '__main__':
    main()
