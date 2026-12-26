"""Generate boundary B from C02 alone, or reconstruct the index census.

Use 'input 155' to emit the problem. 'verify FILE 155' rebuilds all
integer rows before loading any reference cycles. See notes/1494-boundary-b.md.
"""
import csv
import sys
from pathlib import Path

from SmallMachine1494Pairs import scan

C02 = 0x2c51ad79ef1bf331b4d6ca2f8b07eeded559
CUT = 48


def boundary(rows, h):
    result = []
    for x in rows:
        q = 0
        for i in range(h):
            y = ((x >> i) & 1) ^ (q != 0)
            q = (q+1) % 3 if y else 0
        upper = x >> h
        result.append((upper, 2*q + ((upper & 1) ^ (q != 0))))
    return result


def problem():
    rows = [C02]
    for _ in range(23):
        rows.append(scan(0, rows[-1]) >> 1)
    assert len(set(rows)) == 24 and scan(0, rows[-1]) >> 1 == C02
    b = boundary(rows, CUT)
    assert all(b[:k]*(24//k) != b for k in (1, 2, 3, 4, 6, 8, 12))
    return b


def reconstruct(word, h, b):
    # Ring identity from notes/1494-structure.md §1(c). At column j the
    # emission is bit j-1 of the following row. At j=0 it is the parity.
    p = len(word)
    assert p and p % len(b) == 0 and set(word) <= {'0', '1'}
    rows, states = [0]*p, [0]*p
    width = h + max(x.bit_length() for x, _ in b)
    emitted = list(map(int, word))
    # The dropped bit means the last real row bit is emitted at j=width.
    for j in range(width+1):
        bits = []
        for t, out in enumerate(emitted):
            x = out ^ (states[t] != 0)
            rows[t] |= int(x) << j
            bits.append(x)
            states[t] = (states[t]+1) % 3 if out else 0
        emitted = bits[1:] + bits[:1]
    assert not any(states) and not any(emitted)
    assert len(set(rows)) == p
    assert boundary(rows, h) == b*(p//len(b))
    assert [scan(0, x) >> 1 for x in rows] == rows[1:]+rows[:1]
    return min(rows)


def verify(path, height, b):
    entries = []
    seen = set()
    lines = path.read_text().splitlines()
    assert len(lines) == height, 'incomplete run'
    for expected, line in enumerate(lines, 1):
        h, live, peak, *words = line.split()
        h = int(h)
        assert h == expected and 0 < int(peak) <= int(live) <= 24*int(peak)
        for word in words:
            x = reconstruct(word, h, b)
            assert x not in seen
            seen.add(x)
            entries.append((h, len(word), word, x))

    # Only after reconstruction, open the reference lists and match minima.
    from SmallMachine1494Holdout import PERIOD_24
    from SmallMachine1494Period96 import source
    names = {x: f'C{i:02}' for i, x in enumerate(PERIOD_24, 1)}
    names[source()[0]] = 'D'
    found = {names.get(x) for _, _, _, x in entries}
    controls = {f'C{i:02}' for i, x in enumerate(PERIOD_24, 1)
                if i > 1 and x.bit_length()-94 <= height}
    if height >= 155:
        controls.add('D')
    assert found - {None} == controls, (found, controls)
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['height', 'period', 'phase_zero_parity', 'minimum_hex', 'reference'])
    for h, p, word, x in entries:
        out.writerow([h, p, word, hex(x), names.get(x, 'new')])
    print(f'Height {height}: {len(entries)} cycles verified, {len(controls)} controls',
          file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable verification')
    b = problem()
    if len(sys.argv) == 3 and sys.argv[1] == 'input':
        print(len(b), int(sys.argv[2]), *(code for _, code in b))
    elif len(sys.argv) == 4 and sys.argv[1] == 'verify':
        verify(Path(sys.argv[2]), int(sys.argv[3]), b)
    else:
        sys.exit('Use input HEIGHT or verify LOG HEIGHT')
