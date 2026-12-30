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

## The restart of 28 December

The first version built a text label for every seed with `sprintf` and kept the
LZ78 trie in a `std::unordered_map`. On macOS `sprintf` takes a process-wide
locale lock, so 32 threads spent their time in the kernel waiting for it (279 s
of kernel time against 19 s of user time in the panic report), and the Mac
Studio restarted with a spinlock timeout at 19:48 UTC, 100 minutes into the
run. Six blocks of 11286 had finished (seeds below 1,610,612,736, nothing
reported).

Fixed: the label is built only for a reported seed, and the trie is a fixed
per-thread table, so the per-seed path makes no library call and no
allocation. Checked in the cloud on six cases (three machines, plain and
patterned seeds, three control machines): summaries byte-identical and the
same 3,088 reports; user time down by a third; kernel time 0.00 s. The cloud
container has 4 cores and Linux, where the old version showed no kernel time
either, so the lock itself was not reproduced here.

Rule for tools that run on the Mac with many threads: nothing in the
per-item loop may call into the C library (formatting, allocation, locale,
time). Look at `sys` time against `user` time in a one-minute test before a
long run.

## 1611 and 20358 (mode 2, 30 December)

These two maps are not one-to-one, so two things change.

- A cycling orbit need not return to its seed. Cycles are found with one saved
  row (Brent's method), so memory stays constant.
- Orbits merge. Below 2^20, 710,383 seeds of 1611 survive the two skips but
  they lie on only 3,155 orbits (20358: 714,521 seeds, 2,228 orbits). Mode 2
  hashes the first row of width at least 64 of each orbit into a shared
  fixed-size table and measures an orbit once. The count does not depend on
  that width (48, 64, 96, 128 all give 3,155), and it grows by 1.66 per bit of
  range (23,932 below 2^24), the known merging rate.

Sound because a seed is skipped only when its row equals a row already
measured, up to a 64-bit hash collision (about 10^-5 chance over a run of
10^7 keys). If the table reaches 3/4 full, later seeds are all measured.

Ordinary orbits on these two machines score lower than on the permutations:
whole run 215 to 228, last 1,000 symbols 253 to 279 (1.4 million seeds). Cuts
for these machines: 190 and 225. Control growers: 36 to 140, as before.

Cloud pilot (4 cores): all seeds below 2^24 in 57 CPU seconds per machine,
3.4 microseconds per seed, kernel time 0.04 s. Run with
`./run-merging.sh THREADS 36`.
