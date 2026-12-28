"""Reproduce the five-count encoding and the sharp six-count potential.
Also give an eight-observation example of the all-horizons theorem.
Binary strings in this file are written in scan order (low bit first).
"""
from pathlib import Path

from SmallMachine11286Frequency import tick
from SmallMachine11286Multiplicity import multiplicity
from SmallMachine11286PowerCycles import TABLE, decode, scan


def number(word):
    return int(word[::-1], 2) if word else 0


def profile(x, n):
    out = []
    for _ in range(n):
        out.append(multiplicity(x))
        x = tick(x)
    return tuple(out)


def five(a, b, c, d, e, extra=0):
    assert min(a, b, c, d, e, extra) >= 0
    return number('11101' + '011101'*extra + '0111000100' + '01100000100'*e +
                  '00' + '111100'*a + '000' + '10100000'*b + '111000'*c + '100000'*d)


def column(modes, b, start):
    new = []
    charge = []
    for m in modes:
        q = (0, 1, 2, 1, 0)[m]
        charge.append(int(m >= 3 and b))
        r, out = TABLE[2*q+b]
        new.append(3+b if q == 2 else r)
        b = out
    if start:
        new.append(b)  # A read b. Drop the output of this newly started row.
    return tuple(new), charge


def certificate():
    states = [()]
    ids = {(): 0}
    edges = []
    for u in states:
        row = []
        for b in (0, 1):
            v, charges = column(u, b, len(u) < 6)
            if v not in ids:
                ids[v] = len(states)
                states.append(v)
            row.append((ids[v], sum((2 if i == 5 else -9)*c for i, c in enumerate(charges))))
        edges.append(row)
    assert len(states) == 463
    h = [None]*len(states)
    h[0] = 0
    for _ in states:
        changed = False
        for u, row in enumerate(edges):
            for v, cost in row:
                if h[v] is None or h[v] < h[u]+cost:
                    h[v] = h[u]+cost
                    changed = True
        if not changed:
            break
    assert h[0] == 0 and h[ids[(0,)*6]] == 6
    assert all(h[v] >= h[u]+cost for u, row in enumerate(edges) for v, cost in row)
    # Lean independently checks the rows against the actual scanner semantics.
    rows = []
    for u, value, ((a, _), (b, _)) in zip(states, h, edges):
        modes = ','.join(map(str, u))
        rows.append(f'  ⟨[{modes}],{6-len(u)},{value},{a},{b}⟩')
    path = Path(__file__).resolve().parents[1]/'lean/SmallMachine11286Prediction.lean'
    assert ',\n'.join(rows)+']' in path.read_text()
    print('Reproduced all', len(states), 'Lean potential rows')


# From eight fresh modes to eight fresh modes, without any deletions.
# ONES costs one everywhere. Each other word adds one extra
# event at exactly one coordinate. This is just an eight-row example.
UNITS = (
    '1100000110111010000000',
    '10101010111100000000',
    '11110101100011100000000',
    '1110010111111000000000',
    '100000001010011010000000000',
    '1011111100011100000000',
    '11000001001101000000000',
    '10010001000111110000000',
)
ONES = '101111110001100000000'


def eight(offsets, extra=0):
    """Realize offsets plus a common baseline of sum(offsets)+extra."""
    assert len(offsets) == 8 and min(*offsets, extra) >= 0
    word = ONES*extra + ''.join(w*k for w, k in zip(UNITS, offsets))
    return number(word) << 7


def check_blocks():
    for j, w in enumerate((ONES,)+UNITS):
        modes = (0,)*8
        totals = [0]*8
        for b in w:
            modes, charges = column(modes, int(b), False)
            totals = [a+c for a, c in zip(totals, charges)]
        assert modes == (0,)*8 and totals == [1+int(i == j) for i in range(1, 9)]
    for shift in range(6):
        w = ('101110'*2)[shift:shift+6]
        # All three initial scanner states give the same eventual phase.
        # Check two consecutive equal states, no events on the third
        # block (including its seam) and the emitted rotation.
        for q in range(3):
            ends, outputs = [], []
            for lap in range(4):
                bits = ''
                for i, bit in enumerate(w):
                    if lap >= 2:
                        assert q != 2 or w[(i+1) % 6] == '0'
                    q, out = TABLE[2*q+int(bit)]
                    bits += str(out)
                ends.append(q)
                outputs.append(bits)
            assert ends[1] == ends[2] == ends[3]
            assert outputs[2] == outputs[3] == w[2:]+w[:2]
    for m in range(1, 25):
        z = number('011110'*m)
        assert multiplicity(z) == m and scan(z) == number('010111'*m)
        for k in (4*m+1, 4*m+3):
            u = decode(1+2**k, 0)
            assert u.bit_count() == 1+(k-1)//2


def main():
    certificate()
    check_blocks()
    for tup in ((0,0,0,0,0), (2,0,1,0,3), (9,2,6,5,3)):
        x = five(*tup)
        assert profile(x,5) == tup == profile(five(*tup,extra=20),5)
        print('five', x, tup)
    for n in range(10):
        x = number('101111110'+'101110101110001000000000100110110'*n)
        y = number('0011110'+'011110'*n)
        assert profile(x,6) == (n+1,n+1,0,0,0,9*n+1)
        assert profile(y,6) == (n+1,0,0,0,0,0)
    assert profile(570, 6) == (0,0,0,0,0,3)
    offsets = (0,1,0,2,0,0,1,0)
    x = eight(offsets)
    assert profile(x, 8) == tuple(sum(offsets)+a for a in offsets)
    print('eight', x, profile(x,8))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")
    main()
