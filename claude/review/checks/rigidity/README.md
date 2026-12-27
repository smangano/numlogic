# Checks for the review of the rigidity proposal (PR 107)

Both programs are standalone C++ (`g++ -O3 -march=native -o X X.cpp`). The tick is the plain scan of 1494, low bit first, read through the zero tail until state A, then shifted right by one.

- `excursion.cpp N`: for n = 1..N, the widest value reached by any seed of exactly n bits, following each orbit until a value repeats. N = 24 takes about 4 minutes on four cores here. Output for n = 1..24: 2, 5, 5, 6, 7, 9, 14, 14, 14, 14, 18, 18, 18, 19, 21, 27, 27, 27, 28, 30, 33, 33, 34, 36. The seed 2 runs 2, 7, 14, 29, so the trial bound of 2n bits fails at n = 2.
- `conflict.cpp [tight]`: for n = 2..14, the rows reached from seeds below 2^n, their distinct high halves, and the proposal's two-path conflicts: a reached row and a row with the same high half whose orbit passes the ceiling. Ceilings 2n and 2n+1, or with `tight` the widest value actually reached. Under a second for both modes.
