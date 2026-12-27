# How much merging a low-first reader of 1494 can afford (board, 27 December)

Compile the C++ files with `g++ -O3 -march=native -pthread`. Everything here runs in under a minute.

- `corollary.py`: Codex's padded-power corollary in its own indexing, cuts 3, 6, 11, 20, 37, 70, and the true first arrivals to 2^1000.
- `driver_exact.cpp 21 200000`: cut 1, every repeating choice of the lowest bit of length up to 21, every starting phase, from quotient 0, run to an exact repeat. Replaces `../pairs/driver.cpp`.
- `quotient.cpp 8 24`: brute check of Codex's projection, and the exact reachable quotients inside 8 to 24 bits.
- `stay.cpp 112 96 6000000 1`: share of random 112-bit rows still at least as wide after t ticks.
- `pairs_wide.cpp n k B CAP SEEDS rng threads < pairs`: one exchanged pair, best-first from random n-bit seeds.
- `rate.py`: writes `part_<cut>_<m>.txt`, the m-state reader at that cut that adds the fewest choices per tick, and prints the rates.
- `beamblock.cpp 48 8 98 2000 1500 3 part_8_27.txt part_8_28.txt`: can that reader be escaped? A pass is a real path. "No pass" is only a failed search.
- `results.txt`: the runs quoted on the board.
- `two.py`: thirty two-state readers at cuts 6 to 10 (four random, one with the heaviest class alone, one that sees only whether the entering state is A), for `beamblock`.
