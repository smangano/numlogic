"""Small regressions for both index representations. No height-155 run required.

Usage: python3 -B experiments/SmallMachine1494BoundaryBCheck.py INDEX AUDIT
where AUDIT is the existing SmallMachine1494CutAudit.cpp executable.
"""
from itertools import product
from pathlib import Path
import subprocess
import sys

from SmallMachine1494BoundaryB import problem, reconstruct
from SmallMachine1494PeriodicCuts import closed_blocks, inputs, interface, strips


def run(args, line):
    return subprocess.run(args, input=line+'\n', text=True, capture_output=True,
                          check=True).stdout.splitlines()


def aligned(word, p):
    # A cycle can intersect phase zero several times.
    return min(word[i:]+word[:i] for i in range(0, len(word), p))


def check(index, audit, trace, height, literal=False):
    p = len(trace)
    line = f"{p} {height} " + ' '.join(str(2*s+e) for s, e in trace)
    reference = [list(map(int, row.split()))[1:] for row in run([audit], '0 '+line)]
    expected = []
    for switch in ([], [str(height-17)]):
        log = run([index]+switch, line)
        assert len(log) == len(reference)
        result = []
        for row, ref in zip(log, reference):
            h, count, peak, *words = row.split()
            assert [int(h), int(count), *sorted(map(len, words))] == ref
            result.append((int(peak), sorted(aligned(w, p) for w in words)))
        if not switch:
            expected = result
        assert expected == result
    if literal:
        levels = list(strips(trace, height))
        assert len(levels) == len(reference) - (reference[-1][1] == 0)
        for h, edges in levels:
            words = [''.join(str(v & 1) for v in cycle) for cycle in closed_blocks(edges)]
            assert expected[h-1][1] == sorted(aligned(w, p) for w in words)
    return expected


def main(index, audit):
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    for a, b in product(range(6), repeat=2):
        check(index, audit, [divmod(a, 2), divmod(b, 2)], 18, literal=True)
    sources = inputs()
    for label, cut, height, target in [('C16', 16, 28, 'D'), ('P05', 20, 38, 'C01')]:
        rows = sources[label]
        high, trace = interface(rows, cut)
        result = check(index, audit, trace, height)
        words = [w for w in result[-1][1] if len(w) == 2*len(rows)]
        assert len(words) == 1
        x = reconstruct(words[0], height, list(zip(high, (2*q+b for q,b in trace))))
        if target == 'D':
            from SmallMachine1494Period96 import source
            assert x == source()[0]
        else:
            assert x == sources[target][0]
    b = problem()
    out = check(index, audit, [divmod(code, 2) for _, code in b], 100)
    assert sum(len(w) for _,w in out) == 6
    print("36 short traces, two doubled periods and B through 100 verified")


if __name__ == '__main__':
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
