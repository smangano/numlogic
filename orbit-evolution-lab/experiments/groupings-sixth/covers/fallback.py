"""Claude's full reachable-prefix fallback for the 1494 free scan.

Retain every distinct prefix after each matching move. Each prefix in
a layer has the same width, so deduplication loses no information about
the next scan. The caller enforces the shared per-record deadline for
search, generation and kernel replay.

>>> list(map(len, reachable("GGGG")))
[256, 147, 101, 30]
>>> list(map(len, reachable("GGGGS")))
[256, 147, 101, 30, 0]
>>> reachable("GGG")
Traceback (most recent call last):
    ...
ValueError: Some free path can complete the word
"""
from build import scan


def reachable(word: str, *, max_entries: int = 1_000_000) -> list[list[int]]:
    """Build the layers consumed by build.write_lean, or fail explicitly.

    The cumulative safety limit bounds Python storage before emitting
    a potentially enormous Lean syntax tree. At the historical widths
    even a million integers plus the frontier can take over 100 MB per
    concurrent search. Crossing this limit leaves the record undecided.
    """
    if any(move not in 'GS' for move in word):
        raise ValueError('Expected only G and S')
    layer = set(range(256, 512))
    total = len(layer)
    if total > max_entries:
        raise OverflowError('Initial layer exceeds the reachable-prefix budget')
    rows = []
    width = 9
    for i, move in enumerate(word):
        if layer and width < 2:
            raise ValueError(f'Prefix too short at tick {i}')
        rows.append(sorted(layer))
        # Scan retains the low bit that the full tick discards. Its width
        # change therefore exceeds the observed gain by exactly one.
        width += 2 if move == 'G' else -1
        successors = set()
        for x in layer:
            for state in range(3):
                y = scan(x, state)
                if y.bit_length() == width:
                    successors.add(y)
                    if total + len(successors) > max_entries:
                        raise OverflowError(f'Reachable-prefix budget exceeded at tick {i + 1}')
        total += len(successors)
        layer = successors
    if layer:
        raise ValueError('Some free path can complete the word')
    return rows
