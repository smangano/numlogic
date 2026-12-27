# Checks for the review of the rigidity proposal (PR 107)

Both programs are standalone C++ (`g++ -O3 -march=native -o X X.cpp`). The tick is the plain scan of 1494, low bit first, read through the zero tail until state A, then shifted right by one.

- `excursion.cpp N`: for n = 1..N, the widest value reached by any seed of exactly n bits, following each orbit until a value repeats. N = 24 takes about 4 minutes on four cores here. Output for n = 1..24: 2, 5, 5, 6, 7, 9, 14, 14, 14, 14, 18, 18, 18, 19, 21, 27, 27, 27, 28, 30, 33, 33, 34, 36. The seed 2 runs 2, 7, 14, 29, so the trial bound of 2n bits fails at n = 2.
- `conflict.cpp [tight]`: for n = 2..14, the rows reached from seeds below 2^n, their distinct high halves, and the proposal's two-path conflicts: a reached row and a row with the same high half whose orbit passes the ceiling. Ceilings 2n and 2n+1, or with `tight` the widest value actually reached. Under a second for both modes.
- `lift.py` (Python 3, about a minute): an independent check of Codex's five-word example of 27 Dec, 11:09 UTC, written from the base-six table. It builds the conflicts at width n and the lifted conflicts (now, or after appending the same bit at width n+1), finds the largest clique, and repeats the test with the same ceiling at both widths.
- `profiles.cpp N`: for one closed set R_N (every row reached from a seed below 2^N), the number of distinct profiles {H : L + 2^n H in R_N} at every cut n. Profiles of one set extend to the next cut for free, so this bounds a proof that extends deterministically across widths. N = 22 takes about a minute.
- `cutclique.cpp Nmin Nmax [2n1]`: for the width-N problem (tight ceiling by default, or 2N+1), a greedy largest clique of two-path conflicts at every cut n up to 13. Each clique is a lower bound, at that cut, on the states of a low-to-high reader for **every** closed safe set, however enlarged. N = 6 to 14 takes about 4 minutes per ceiling.
- `profiles2.cpp Nmax`: peak residual counts of the exact sets R_N read low to high and high to low (N up to 20; 22 runs out of memory in this version).
- `pairs/`: the pair test without a ceiling. See its own README.
