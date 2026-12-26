"""Lower bounds on regular certificates for 1494, boundary B.

Run with python3 -B experiments/SmallMachine1494BoundarySplice.py.

Use only consequences for parity words (all scanners initially in A).
An invariant must accept the repeated bottom of every real completion
by closure, and must reject every bottom not fixed by cyclic shift 48.
Splices below are tests of proposed invariants, NOT new integer cycles.
"""

from SmallMachine1494BoundaryB import boundary, problem, reconstruct
from SmallMachine1494PeriodicCuts import PERIOD_24, orbit
from SmallMachine1494Period96 import source


def rotate(word, k):
    k %= len(word)
    return word[k:] + word[:k]


def controls():
    """Find the allowed starts by matching all three boundary fields."""
    target = problem()
    assert len(target) == 24 and len(PERIOD_24) == 28
    high_width = min(u.bit_length() for u, _ in target)
    rows = [(f'C{i:02}', orbit(x, 24)) for i, x in enumerate(PERIOD_24, 1)]
    rows.append(('D', source()))
    aligned = {}
    for name, cycle in rows:
        height = min(cycle).bit_length() - high_width
        cut = tuple(boundary(cycle, height))
        choices = [i for i in range(len(cycle))
                   if rotate(cut, i) == tuple(target) * (len(cycle)//24)]
        assert len(choices) == (0 if name == 'C01' else len(cycle)//24)
        for j, i in enumerate(choices):
            key = f'D{j}' if name == 'D' else name
            word = ''.join(str(x & 1) for x in rotate(cycle, i))
            assert reconstruct(word, height, target) == min(cycle)
            assert all(rotate(word, d) != word for d in range(1, len(word)))
            aligned[key] = word * (48//len(word))
    assert len(aligned) == len(set(aligned.values())) == 29
    return aligned


def factors(aligned, tagged):
    """Each vertex name gives a control and a phase in the B lap.

    Its label is 48 bits from that starting point. D occurs in both
    alignments at phase zero. Thus all shifts are present.
    """
    return {(key, i): (i if tagged else None, rotate(w, i))
            for key, w in aligned.items() for i in range(24)}


def graph(vertices, k):
    """Allowed length-k windows give edges between (k-1)-bit contexts.

    Each edge remembers a control that forces it. Clock phase, when
    available, is part of the context. k never exceeds 48 here.
    """
    edges = {}
    for key, (phase, bits) in vertices.items():
        context = phase, bits[:k-1]
        edges.setdefault(context, {})[bits[k-1]] = key
    return edges


def threshold(aligned, tagged):
    """First k at which every allowed context forces its next bit."""
    vertices = factors(aligned, tagged)
    assert len({bits for phase, bits in vertices.values()}) == 696
    for k in range(2, 49):
        edges = graph(vertices, k)
        if all(len(out) == 1 for out in edges.values()):
            break
    else:
        raise AssertionError('no deterministic threshold')

    # A forced next bit forever places any allowed cyclic bottom on
    # one observed orbit. To show sharpness, splice at a fork for k-1.
    assert len(edges) == len(vertices)
    smaller = graph(vertices, k-1)
    fork = next(out for out in smaller.values() if len(out) == 2)
    left, right = fork["0"], fork["1"]
    phase, u = vertices[left]
    other, v = vertices[right]
    assert phase == other and u[:k-2] == v[:k-2] and u[k-2] != v[k-2]
    # Return to phase zero when the left-hand end is distinguished.
    splice = rotate(u+v, -(phase or 0))
    assert len(splice) == 96 and rotate(splice, 48) != splice
    for i in range(96):
        part = rotate(splice, i)[:k-1]
        assert part[-1] in smaller[i % 24 if tagged else None, part[:-1]]
    print('phase-tagged' if tagged else 'phase-agnostic',
          'minimum window', k, 'fork', left, right, 'overlap', u[:k-2])
    print('  splice at width', k-1, splice)
    return k


def fooling(words, offsets):
    """Fooling pairs for ordinary NFAs, Glaister & Shallit, Thm. 1.

    Split w^3 after 48+i bits. With fixed input length modulo 24, i
    is 0 or 24 (24 only for primitive D). With length checked by the
    invariant, i can also carry the other 23 residues.

    Crossing distinct pairs with equal offsets puts different 48-bit
    words at the beginning and the end of a word of length 144. For
    unequal offsets a shift-48 period would force the 48-bit pieces
    at BOTH ends to have periods dividing the crossed word length.
    """
    pairs = []
    for w in words:
        for i in offsets:
            if i >= 24 and rotate(w, 24) == w:
                continue
            pairs.append(((w*3)[:48+i], (w*3)[48+i:]))
    for i, (u, v) in enumerate(pairs):
        assert rotate(u+v, 48) == u+v
        for j, (_, t) in enumerate(pairs):
            if i != j:
                assert rotate(u+t, 48) != u+t
    return len(pairs)


def main():
    aligned = controls()
    print('Verified 27 period-24 controls and D, with 29 aligned 48-bit words.')
    tagged = threshold(aligned, True)
    untagged = threshold(aligned, False)
    rooted = fooling(aligned.values(), (0, 24))
    checked = fooling(aligned.values(), range(48))
    rotations = (bits for _, bits in factors(aligned, False).values())
    unrooted = fooling(rotations, (0, 24))
    print('ordinary NFA lower bounds')
    print('  phase zero, external length check:', rooted)
    print('  phase zero, internal length check:', checked)
    print('  all rotations, external length check:', unrooted)
    assert (rooted, checked, unrooted) == (31, 744, 744)
    assert tagged == untagged == 18


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable verification')
    main()
