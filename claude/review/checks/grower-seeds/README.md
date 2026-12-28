# Seed scan for a regular escaping orbit on 11286, 23643, 28724

Question (Sal, 28 Dec 2026): can heavy compute find a start whose growth is
regular enough to prove by induction? One such start settles its machine.
The earlier search (`claude/automata/bounce.py`, board entry "Runaway
patterns") covered every seed below 2^20 and found none.

`seedscan.cpp` runs each seed 3,000 ticks and writes the symbol sequence
(width change, two low bits). It reports a seed if the last half of that
sequence is exactly periodic (period up to 700), or if it compresses: LZ78
phrases per 1,000 symbols at most 215 over the whole run, or at most 240 in
the last 1,000 symbols, or if the width gain is at most ticks/40. A seed is
dropped when its orbit returns to it (a cycle) or falls below it (the orbit is
then covered from the smaller seed; valid because the three maps are
permutations and the range is scanned in full).

Checks made on 28 Dec 2026 in the cloud container:

- The tick agrees with `mach.py` on all seeds below 2^12 (400 ticks, three
  machines: same survivors, same total gain).
- Ordinary seeds are tightly placed: whole-run measure 237 to 248, last-1,000
  measure 281 to 305 (786,000 seeds near 2^33 and 71,000 below 2^18), gain 2/32
  to 4/32 per tick. Nothing in between and the cuts.
- Positive controls: about 400 other table codes, seeds below 64, 1,500 ticks.
  Exactly periodic growers score 36 to 72, aperiodic regular growers (for
  example 5625 from 5, 6439 from 27, 3035 from 12) score 58 to 140.

Limits. A regular start whose pattern begins after about tick 2,000 is missed.
A report is a candidate only: it has to be proved with `bounce.py`
(`prove_fixed`) or by hand. Patterned seeds are u v^k w, low bits first, with
u up to 6 bits, v up to 12, w up to 6, k = 12 and 13.

Build and run: `c++ -O2 -std=c++17 -pthread -o seedscan seedscan.cpp`, then
`./run.sh THREADS 32`. Output: `scan.log` (one summary with histograms per
block of 2^28 seeds) and `flagged.txt`.
