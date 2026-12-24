"""The substitution G on its own (no low-cell deletion), exhaustively by width.

Claims tested: every G-orbit becomes periodic with period dividing 4; the
periodic words are exactly the concatenations of 0 and the four five-cell
words 11110 -> 10100 -> 11100 -> 10111 -> 11110 (plus high zeros); how far
the top rises and how long the transient is.

Usage: pure_g.py [MAXWIDTH]
"""
import sys, re
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
from blocks_14247 import G
N = int(sys.argv[1]) if len(sys.argv) > 1 else 18
UNIT = re.compile(r'^(0|11110|10100|11100|10111)*$')

def unit_word(w):
    # pad so that a last unit ending in zeros is complete
    return any(UNIT.match(w + '0' * k) for k in range(3))

for n in range(1, N + 1):
    worst_t = worst_rise = 0; bad_period = bad_shape = 0
    for x in range(1 << (n - 1), 1 << n):
        w = format(x, 'b')[::-1]
        seen = {}; t = 0; rise = 0
        while w not in seen:
            seen[w] = t; w = G(w).rstrip('0'); t += 1
            rise = max(rise, len(w) - n)
        per = t - seen[w]
        if 4 % per: bad_period += 1
        if not unit_word(w): bad_shape += 1
        worst_t = max(worst_t, seen[w]); worst_rise = max(worst_rise, rise)
    print(f'width {n:2d}: period fails {bad_period}, shape fails {bad_shape}, '
          f'longest transient {worst_t}, largest rise {worst_rise}', flush=True)
