"""Do real orbits make any move word that no top spells?  (Section 7.2 of notes/1494-structure.md.)
Collects (a) every T-letter move word spelled by a top, by a search over tops, and (b) every T-letter window of the
move sequences of all inputs below 2^N, narrow rows included.  Expect (b) inside (a), except for windows whose last tick lands on the fixed point 0.
Usage: python3 -B spelled_words.py T N [DEPTH]    (defaults 7 15 36; about 3 minutes)"""
import sys
from scan import F
from top_history import back_moves
T = int(sys.argv[1]) if len(sys.argv) > 1 else 7
N = int(sys.argv[2]) if len(sys.argv) > 2 else 15
DEPTH = int(sys.argv[3]) if len(sys.argv) > 3 else 36
spelled = set(); stack = [[1]]; undecided = 0
while stack:
    top = stack.pop(); mv = back_moves(top)
    if len(mv) >= T: spelled.add(''.join(reversed(mv[:T])))
    elif len(top) >= DEPTH: undecided += 1
    else: stack.append(top + [0]); stack.append(top + [1])
real = set(); into_zero = set()
for x in range(1, 1 << N):
    y = x; w = ''
    for _ in range(T + 40):
        y2 = F(y)
        if y2 == 0:                       # the fixed point 0 has no top: windows ending on it are listed apart
            into_zero.add((w + 'S')[-T:]); break
        w += 'G' if y2.bit_length() > y.bit_length() else 'S'; y = y2
    for i in range(len(w) - T + 1): real.add(w[i:i + T])
gain = lambda s: sum(1 if c == 'G' else -2 for c in s)
print(f"T = {T}: words spelled by tops {len(spelled)} of {2 ** T}; tops still undecided at depth {DEPTH}: {undecided}")
print(f"words seen in the orbits of all inputs below 2^{N}: {len(real)}; seen but not spelled: {sorted(real - spelled)}")
print("windows whose last tick lands on the row 0, not spelled:", sorted(w for w in into_zero - spelled if len(w) == T))
print("largest gain of a spelled word:", max(map(gain, spelled)), " of a seen word:", max(map(gain, real)))
