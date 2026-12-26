"""Exact 1494 stream search over prolongable non-erasing substitutions.

Run with python3 -B experiments/SmallMachine1494VariableSearch.py.
Add --extended for the two longer six-letter, image-length-at-most-three
checks. These include the five-letter checks, so do not sum the totals.

Image lengths are individually chosen from 1 through m. Letter 0 has an
image beginning in 0 of length at least two. Each hidden letter has a
visible bit, and only letters reachable from 0 are counted. Exclude
constant-length tables even when the larger alphabet has unused letters.

We read the hidden fixed point from the left in a queue. Its first
letter produces at least two letters. Every subsequent letter produces
at least one, so we never have to guess a future input. Number letters
in order of first appearance, choosing a color as each new letter is
created. A new image is generated on the first expansion of its source.
After the trie of possible 25-digit prefixes runs out, continue assigning
images until every reachable letter has an image, even when an expansion
straddles the cutoff. Testing failed prefixes eliminates whole subtrees.
Counts are colored rules up to renaming. Different such rules can still
present the same visible sequence. A finite pass could not prove success.
"""
from argparse import ArgumentParser
from collections import Counter

from SmallMachine1494StreamSearch import (
    BITS, DEPTH, LIMIT, block_failure, display, failure, terminal_words,
)


# (maximum length, letter budget, extra initial one) -> (complete tables, wrong
# entering bit, wrong phase, repeated block, last stream rejection,
# last rejection among all tests). The block test is only run on
# candidates that pass the stream screen through LIMIT.
BUDGETS = ((2, 8), (3, 5))
EXPECTED = {
    (2, 8, 0): (303570, 170211, 133309, 50, 115, 520),
    (2, 8, 1): (72798, 48219, 24567, 12, 109, 468),
    (3, 5, 0): (5463, 3667, 1796, 0, 77, 77),
    (3, 5, 1): (2116, 1228, 888, 0, 62, 62),
    (3, 6, 0): (7781235, 5086070, 2695130, 35, 109, 520),
    (3, 6, 1): (5851338, 3365684, 2485633, 21, 178, 403),
}


def tables(m, budget, extra, words):
    """Yield tables passing the trie, excluding constant lengths."""
    cutoff = DEPTH + extra
    trie = {BITS[1]*extra + w[:i] for w in words for i in range(1, DEPTH+1)}
    images = []
    colors = bytearray([1])
    hidden = bytearray([0])

    def assign(i, start, remaining, visible):
        # For i=0 the leading 0 of the image has already been supplied.
        if not remaining:
            images.append(bytes(hidden[start:]))
            yield from visit(i+1, visible)
            images.pop()
            return
        for x in range(min(len(colors)+1, budget)):
            fresh = x == len(colors)
            for b in ((0, 1) if fresh else (colors[x],)):
                prefix = visible + BITS[b]
                if len(prefix) <= cutoff and prefix not in trie:
                    continue
                if fresh:
                    colors.append(b)
                hidden.append(x)
                yield from assign(i, start, remaining-1, prefix)
                hidden.pop()
                if fresh:
                    colors.pop()

    def visit(i, visible):
        # Consume runs of assigned letters without branching.
        initial = len(hidden)
        while True:
            if len(images) == len(colors) and len(visible) >= cutoff:
                if any(len(v) != len(images[0]) for v in images):
                    yield bytes(colors), tuple(images), bytes(hidden), i, visible
                break
            x = hidden[i]
            if x == len(images):
                for size in range(1, m+1):
                    yield from assign(i, len(hidden), size, visible)
                break
            image = images[x]
            visible += bytes(colors[a] for a in image)
            if len(hidden) < cutoff and visible[:cutoff] not in trie:
                break
            hidden.extend(image)
            i += 1
        del hidden[initial:]

    for size in range(2, m+1):
        yield from assign(0, 0, size-1, BITS[1])


def check(colors, images, hidden, i, visible, extra):
    """Stream failure in the first LIMIT digits of E, then block test."""
    queue = bytearray(hidden)
    prefix = visible[extra:DEPTH+extra]
    while len(prefix) < LIMIT:
        if len(queue) == len(prefix)+extra:
            queue.extend(images[queue[i]])
            i += 1
        b = colors[queue[len(prefix)+extra]]
        prefix += BITS[b]
        if b == 0:
            bad = failure(prefix)
            if bad is not None:
                row, cause = bad
                return len(prefix), (cause, row)
    return block_failure(prefix) or (LIMIT, None)


def show(name, result):
    n, fail, colors, images = result
    print(f'  {name} at {n}: {fail}, colors {display(colors)}, '
          f'images {" ".join(map(display, images))}')


def search(m, budget, extra, words):
    sizes, stats = Counter(), Counter()
    best = stream = None
    for colors, images, hidden, i, visible in tables(m, budget, extra, words):
        sizes[len(colors)] += 1
        n, fail = check(colors, images, hidden, i, visible, extra)
        result = (n, fail, colors, images)
        stats[fail[0] if fail else 'survive'] += 1
        if not fail and stats['survive'] <= 3:
            show('survived', result)
        if fail and fail[0] in ('boundary', 'phase') and (not stream or n > stream[0]):
            stream = result
        if best is None or n > best[0] or (n == best[0] and fail is None):
            best = result
    print(f'lengths 1..{m}, budget {budget}, word {"1" if extra else ""}E')
    print('  complete by size:', dict(sorted(sizes.items())))
    print('  counts:', stats)
    if stream:
        show('latest stream failure', stream)
    if best and best != stream:
        show('latest rejection or survivor', best)
    return sizes, stats, stream, best


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true',
                        help='also test six letters with image lengths 1 through 3')
    extra_checks = ((3, 6),) if parser.parse_args().extended else ()
    words = terminal_words()
    if len(words) != 96 or any(failure(w) is not None for w in words):
        raise ValueError('unexpected terminal prefixes at depth 25')
    for m, budget in BUDGETS + extra_checks:
        for extra in (0, 1):
            sizes, stats, stream, best = search(m, budget, extra, words)
            result = (sum(sizes.values()), stats['boundary'], stats['phase'],
                      stats['block'], stream[0] if stream else 0, best[0] if best else 0)
            if stats['survive'] or result != EXPECTED[m, budget, extra]:
                raise ValueError('unexpected nonuniform search result')


if __name__ == '__main__':
    main()
