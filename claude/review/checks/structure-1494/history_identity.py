"""Forward and backward counts of a move word are tied (Section 7.2 of notes/1494-structure.md).

For a move word sigma of length T and net gain h:
    P(a wide random input makes the moves sigma) = 2^(T+h) * P(the top of a wide random row spells sigma).
The backward side is an exact sum over tops (cylinder sets); the forward side is counted on all inputs of N bits.
Usage: python3 -B history_identity.py T N [DEPTH]      (defaults 3 20 44; about 2 minutes)
"""
import sys
from fractions import Fraction
from collections import Counter, defaultdict
from scan import F
from top_history import back_moves
T = int(sys.argv[1]) if len(sys.argv) > 1 else 3
N = int(sys.argv[2]) if len(sys.argv) > 2 else 20
DEPTH = int(sys.argv[3]) if len(sys.argv) > 3 else 44
meas = defaultdict(Fraction); rest = Fraction(0); stack = [[1]]
while stack:
    top = stack.pop(); mv = back_moves(top)
    if len(mv) >= T: meas[''.join(reversed(mv[:T]))] += Fraction(1, 1 << (len(top) - 1))
    elif len(top) >= DEPTH: rest += Fraction(1, 1 << (len(top) - 1))
    else: stack.append(top + [0]); stack.append(top + [1])
fwd = Counter()
for x in range(1 << (N - 1), 1 << N):
    y = x; s = []
    for _ in range(T):
        y2 = F(y); s.append('G' if y2.bit_length() > y.bit_length() else 'S'); y = y2
    fwd[''.join(s)] += 1
print(f"T = {T}; tops left undecided at depth {DEPTH}: measure {float(rest):.1e}")
total = Fraction(0); worst = 0.0
for s in sorted(set(fwd) | set(meas)):
    h = sum(1 if c == 'G' else -2 for c in s)
    pb = meas[s].limit_denominator(1000000); pred = pb * Fraction(2) ** (T + h); total += pred
    pf = fwd[s] / 2 ** (N - 1); worst = max(worst, abs(pf - float(pred)))
    print(f"  {s}  gain {h:+d}   backward {str(pb):>9}   2^(T+h) x backward = {str(pred):>8} = {float(pred):.6f}   forward on {N} bits {pf:.6f}")
print("sum of the predicted forward probabilities:", total, "  largest gap to the count:", f"{worst:.1e}")
assert total == 1 and worst < 1e-3
