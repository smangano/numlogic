"""Propose 1494 covers for the three longest words in the public fixture.

This is the search from groupings-guarded/cover.py with an extra cache
outcome. A prefix that works for *every* choice of arriving state, at
every remaining step, works for any extension on its low side. Recognizing
these prefixes avoids revisiting long tails of favorable choices. Lean
checks the resulting covers without trusting any step of this generator.
"""
from functools import cache
from pathlib import Path
from textwrap import fill
import json
import sys

HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parents[1] / 'groupings-audit' / 'fixture.json'
IDS = (80, 65, 88)
LIVE = -1    # All choices work
MIXED = 0    # Mixed or unresolved, including a prefix too short to check
# A positive number is a prefix that refutes every choice.


def table_entry(v):
    q, x = divmod(v, 256)
    y = 0
    for b in range(8):
        out = (x >> b & 1) ^ (q != 0)
        y |= out << b
        q = (q + 1) % 3 if out else 0
    return q * 256, y


TABLE = tuple(map(table_entry, range(768)))


def scan(x, q):
    y, j = 0, 0
    q *= 256
    while x or q:
        q, lo = TABLE[q + (x & 255)]
        y |= lo << j
        x >>= 8
        j += 8
    return y


def covers(word):
    @cache
    def blocked(x, i):
        if i == len(word):
            return LIVE
        if x <= 1:
            return MIXED
        # Once all possible arrivals on a high prefix follow the word,
        # adding a low bit cannot change that. Each scan on the larger
        # input induces one of those arrivals. This applies at every
        # remaining step, not only at the start. Similarly a blocked
        # prefix cannot gain a successful extension.
        shorter = blocked(x // 2, i)
        if shorter != MIXED:
            return shorter
        target = x.bit_length() + (2 if word[i] == 'G' else -1)
        some = False
        every = True
        for q in range(3):
            y = scan(x, q)
            if y.bit_length() == target:
                child = blocked(y, i + 1)
                some |= child <= 0
                every &= child == LIVE
            else:
                every = False
            if some and not every:
                return MIXED
        return LIVE if every else x

    layer = {blocked(x, 0) for x in range(256, 512)}
    rows = []
    for i, letter in enumerate(word):
        if min(layer, default=0) <= 0:
            raise ValueError(f'Uncovered input at tick {i}')
        rows.append(sorted(layer))
        change = 2 if letter == 'G' else -1
        layer = {blocked(y, i + 1) for x in layer for q in range(3)
                 if (y := scan(x, q)).bit_length() == x.bit_length() + change}
    if layer:
        raise ValueError('Some path can complete the word')
    blocked.cache_clear()
    return rows


def trees(row):
    def tree(lo, hi):
        if lo == hi:
            return 'e'
        m = (lo + hi) // 2
        return f'(b {ordered[m]} {tree(lo, m)} {tree(m + 1, hi)})'
    bits = max(row).bit_length()
    ordered = sorted(row, key=lambda p: p << (bits - p.bit_length()))
    return tree(0, len(ordered))


def write_lean(number, entry, rows, out):
    word = [1 if m == 'G' else -2 for m in entry['word']]
    minimum = entry['min_width']
    if len(word) != len(rows) or minimum != 9 + len(word):
        raise ValueError('Unexpected length or threshold')
    print(f"""import CoverTree

/-!
# Record {number} from width {minimum}

Generated with `python3 -B -S build.py {number} > Long{number}.lean`.
{sum(map(len, rows))} prefixes in {len(word)} layers. Every row transition and
the initial coverage are checked by the kernel.
-/

namespace Sixth1494.Covers
open Guarded1494 Tree
open SmallMachineRegular (width)
open OELGrouping (trace)

def word{number} : List Int :=
{fill(str(word),width=99,initial_indent='  ',subsequent_indent='   ')}

namespace R{number}""", file=out)
    for k, xs in enumerate(rows):
        print(f'\ndef r{k} : Tree :=', file=out)
        print(fill(trees(xs), width=99, initial_indent='  ', subsequent_indent='   '), file=out)
    print('\ndef rows : List (List Nat) :=', file=out)
    print(fill('[' + ', '.join(f'r{k}.entries' for k in range(len(rows))) + ']', width=99,
               initial_indent='  ', subsequent_indent='   '), file=out)
    print(f'\ndef r{len(rows)} : Tree := e\n', file=out)
    print('theorem start : Prefix.initial 8 rows = true := by decide +kernel', file=out)
    for k, m in enumerate(word):
        print(f'theorem p{k} : Prefix.layer ({m}) r{k}.entries r{k+1}.entries = true :=\n  sound (by decide +kernel)', file=out)
    print(f"""
theorem valid : Prefix.valid word{number} rows = true := by
  unfold word{number} rows""", file=out)
    for k in range(len(word)):
        print(f'  apply Sixth1494.Covers.cons\n  · exact p{k}', file=out)
    print(f"""  rfl

end R{number}

theorem exclude{number} (x t : Nat) (hx : {minimum} ≤ width x) :
    trace 1494 x t ≠ word{number} :=
  Prefix.excludes R{number}.start R{number}.valid x t hx

#print axioms exclude{number}
end Sixth1494.Covers""", file=out)


if __name__ == '__main__':
    if sys.argv[1] == '--table':
        print(hex(sum((q + y) << (10 * i) for i, (q, y) in enumerate(TABLE))))
        sys.exit(0)
    number = int(sys.argv[1])
    if number not in IDS:
        raise ValueError('Outside the three-record pilot')
    entry = {r['id']: r for r in json.loads(FIXTURE.read_bytes())}[number]
    write_lean(number, entry, covers(entry['word']), sys.stdout)
