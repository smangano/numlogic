"""Search for an affordable return from the positive endpoints of program(k).

Run python3 -B claude/machines/switch_close.py 5 23
or  python3 -B claude/machines/switch_close.py 5 45 --split

Keep the first len(program(k)) - k//2 controls. Generate every possible
endpoint of the remaining k//2 pairs. Each path reads the same parities
up to that endpoint, by SmallMachineStream.before. Enumerate backward
from 0 with no table indexed by the 2**k residues. Increase the combined
search depth one pair at a time, expanding the forward side while it is
small. Recover a shortest strictly profitable closure for this fixed
prefix and length constraint. Replay the complete word directly to
check the result. The computation is exponential in k.
"""

import argparse

from switch_credit import guarded, program, replay, shortcut


def front(k, start, length):
    """Map endpoints to witnesses, packing the first control as the high bit."""
    Q = 1 << k
    half = Q >> 1
    mask = Q - 1
    states = {start: 0}
    for _ in range(length):
        new = {}
        for x, path in states.items():
            m = shortcut(x) & mask
            if not guarded(Q, x):
                new[shortcut(m) & mask] = path << 1
            new[shortcut(m ^ half) & mask] = (path << 1) | 1
        states = new
    return states


def reverse(k, states, credit, limit, extra):
    """DFS backward in one pass. Costs include every step on the way to 0.

    Invert y = T(m) mod Q with m < Q. Either m = 2*y, or m is odd
    and 3*m+1 = 2*y or 2*y+2*Q. For either m, doubling the first
    step gives x = 2*m or x = (2*m-1)/3 mod Q. Both parities have
    just one candidate. The discarded multiple of Q supplies the wire
    modulo 2. Exclude control zero at a guarded first input.
    """
    Q = 1 << k
    mask = Q - 1
    inv3 = pow(3, -1, Q)
    shift = k//2 + extra
    best = limit+1
    hit = None

    def visit(y, n, score, word):
        nonlocal best, hit
        # The extra forward pairs add at most "extra" to the initial credit.
        # The packed path has the exact count of odd inputs in those pairs.
        if (score+credit+extra > 0 and y in states and
                score+credit+(states[y] >> shift)-extra > 0):
            best = n
            hit = y, n, word
            return
        # Every remaining reverse pair can contribute at most one.
        if n+1 >= best or credit+extra+score+best-1-n <= 0:
            return
        n += 1
        z = y << 1
        m = ((z-1)*inv3) & mask
        mids = []
        if z < Q:
            mids.append(z)
        if 3*m+1 == z or 3*m+1 == z+2*Q:
            mids.append(m)
        for m in mids:
            if n >= best:
                return
            # An odd first input earns one more than an even one.
            doubled = m << 1
            odd = ((doubled-1)*inv3) & mask
            a = ((3*odd+1-doubled) >> k) & 1
            if a or not guarded(Q, odd):
                visit(odd, n, score+(m & 1), (word << 1) | a)
            # A final idle 0 -> 0 has weight -1. Removing it always helps.
            if n < best and (n > 1 or doubled != 0):
                visit(doubled & mask, n, score+(m & 1)-1,
                      (word << 1) | (doubled >> k))

    visit(0, 0, 0, 0)
    return hit


def extend(k, states, extra):
    """Grow the forward half by one pair, keeping the best score at each row.

    The low r+extra bits hold the word. The higher bits count odd inputs
    seen in the extra pairs, hence the additional score plus extra.
    """
    Q = 1 << k
    mask = Q-1
    shift = k//2 + extra + 1
    new = {}
    for x, path in states.items():
        mid = shortcut(x) & mask
        base = (path << 1) + (((x & 1)+(mid & 1)) << shift)
        if not guarded(Q, x):
            y = shortcut(mid) & mask
            if new.get(y, -1) < base:
                new[y] = base
        y = shortcut(mid ^ (Q >> 1)) & mask
        if new.get(y, -1) < base+1:
            new[y] = base+1
    return new


def close(k, limit=None):
    """Return (control tuple, length of positive part, endpoint, total weight)."""
    if k < 5 or (limit is not None and limit < 0):
        raise ValueError('Need width at least five and nonnegative bound')
    original = program(k)
    cut = len(original)
    r = k//2
    fixed = original[:-r]
    start, _ = replay(k, fixed)
    _, expected = replay(k, original)
    credit = sum(expected)-cut
    assert credit > 0
    states = front(k, start, r)
    limit = k+5 if limit is None else limit
    depth = min(limit, r+1)
    extra = 0
    while True:
        hit = reverse(k, states, credit, depth, extra)
        if hit is not None:
            break
        if extra+depth >= limit:
            raise ValueError(f'No closing word within search bound for k={k}')
        # All lengths through extra+depth have been excluded. Either choice
        # below tests the next length, with a different split at the meeting row.
        if len(states) < 400000:
            states = extend(k, states, extra)
            extra += 1
        else:
            depth += 1
    meet, n, word = hit
    controls = (fixed + tuple((states[meet] >> i) & 1 for i in reversed(range(r+extra)))
                + tuple((word >> i) & 1 for i in range(n)))
    end, bits = replay(k, controls)
    total = sum(bits)-len(controls)
    assert end == 0 and total > 0 and bits[:2*cut] == expected
    assert replay(k, controls[:cut+extra])[0] == meet
    y = replay(k, controls[:cut])[0]
    return controls, cut, y, total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are active')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--lean', action='store_true', help='Print words as Lean binary literals')
    output.add_argument('--split', action='store_true',
                        help='Print k, cut, endpoint, gain, fixed prefix, chosen suffix, return')
    args = parser.parse_args()
    if not (args.lean or args.split):
        print('k  cut  extra  endpoint  gain  controls (in time order)')
    for k in range(args.first, args.last+1):
        controls, cut, y, gain = close(k)
        word = ''.join(map(str, controls))
        if args.lean:
            print(f'({k}, {cut}, {y}, {gain}, 0b{word}),', flush=True)
        elif args.split:
            start = cut-k//2
            print(k, cut, y, gain, word[:start], word[start:cut], word[cut:] or '-', flush=True)
        else:
            print(k, cut, len(word)-cut, y, gain, word, flush=True)
