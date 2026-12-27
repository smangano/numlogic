# Which prefixes must a proof of 1494 keep apart, at any ceiling?

Checks for the review of 27 Dec on PR 107. C++17 (`g++ -O3 -march=native -pthread -o X X.cpp`) and Python 3.

An exchange of a and b replaces the low k bits of a row by b when they are a, and back. A low-first reader that gives a and b the same state at cut k must accept the closure of the starts under ticks and this exchange. If the closure has a row above c bits, the reader cannot certify the ceiling c. More starts only enlarge the closure, so one path from a seed below 2^N forces the pair for every N' >= N and every ceiling below its widest row.

- `relax.cpp N k B CAP [threads]`: the closure of every pair at cut k, with no ceiling below B bits. Lines: a, b, status (0 closed, 1 passed B bits, 2 row cap), widest row, rows added. `relax 14 6 60 2000000` takes under a second, and `compare.py` compares it with Codex's CSV.
- `cols.py out...`: column word of each prefix, number of column classes per cut, and which closed pairs have different columns. Name the files `<name>_<cut>.txt`.
- `clique.py out...`: largest set of prefixes that are pairwise forced apart.
- `witness.cpp N k B a b ...` and `witness_check.py N k B file`: one explicit path per pair, replayed with the base-six table.
- `beam.cpp 2 400 2000 5000 1`: cut 1, seed 2, lowest bit free. Reaches 116 bits at about tick 600 and 168 bits at tick 4,507 (50 s). `driver.cpp 13 3000`: no repeating choice of the lowest bit of period up to 13 keeps growing from 0. (Growth screen, one phase per word. Superseded by the exact `../budget/driver_exact.cpp`.)
