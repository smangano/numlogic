# Checks behind the review of the two-part plan (PR 103)

- `swaps.py`: which arrangements of the two state swaps survive with m lower columns (28 s).
- `lag.cpp`: paired tables, one per height, with the lag condition. Build `g++ -O3 -march=native -o lag lag.cpp`, run `./lag k L maxheight lag < B.in` (last argument 1 = lag condition on, 0 = off). k = 6 takes seconds.
- `B.in`, `D.in`: period, then the block above the cut and the entering state at each tick, from `problem` in `experiments/SmallMachine1494CutInvariant.py` (B at cut 48 of C02, D at cut 27).
- `births.py P H`: exact enumeration of the columns under B that repeat after P ticks. It stops at 300,000 columns.
- `weight.py DEPTH W SIGN N`: linear program on sampled pairs of columns for a W-tick weight on disagreements (SIGN 1 = may not decrease going down). Kept only pairs with at least DEPTH lower columns. A result of 0 means no weight on the samples; a positive result on samples proves nothing.
