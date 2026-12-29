# Used bits on 1494: a number alone against the numbers that begin with it

Checks for [notes/1494-used-bits.md](../../../../../notes/1494-used-bits.md). Cloud container, 4 cores, 29 December 2026.

| File | What it does | Time |
|---|---|---|
| `solo_vs_fuel.c` | For random inputs x of n bits: the largest width of the whole orbit of x, and of 1,023 rows that have x above 464 fresh random bits (400 ticks, bit-sliced). Prints the two ranks described in the note, and the first tick at which a refuelled row moves differently from x. | `./solo_vs_fuel n 300000 400 16 1`: 7 to 12 minutes |
| `rank_report.py` | Tables from that output. | seconds |
| `fuel_excursion.c` | A row that never runs out of fresh bits: largest gain before the width first falls below the start. Self-check printed: the first move is G with chance 4/7. | `./fuel_excursion 20000000 1000 1`: 17 minutes while sharing the machine |
| `fuel_excursion.log` | Its output for 1.28 billion rows, 1,000 ticks. | |
| `lumps.py` | The exact shares for every input below 2^50 (`../../merged-search/results-1494-50.txt`) divided by the shares in `fuel_excursion.log`. | seconds |
| `svf_*.txt.report` | Output of `rank_report.py` for each width. The raw sample files (6 MB each) are not kept; the seed is 1. | |

Build: `gcc -O3 -fopenmp -o X X.c`.

Two definitions of a climb are used and should not be mixed:

- `solo_vs_fuel` takes the largest width over the whole orbit for x, and over 400 ticks for a refuelled row.
- `fuel_excursion` and the merged search take the largest width before the width first falls below its start.
