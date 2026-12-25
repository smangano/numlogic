# Merged search by columns (copy-flip tables 1494, 14031, 18015)

Checks for the board entries of 2026-12-25, 10:14 UTC and after (bad-cop thread). Run everything from the repository root.

| File | What it does | Time |
|---|---|---|
| `merged.py N [CODE]` | Exhaustive search over the inputs below 2^N, one class of inputs at a time. A class is the set of n-bit inputs with the same column word (the scanner states entering column n at ticks 0 to n); its members have the same rows from tick n on. Prints the largest excursion H(n), the number of classes and the number of inputs by excursion height. | N = 34: 40 s; N = 40: 6 min, about 0.5 GB |
| `excursion.c` | The same table input by input (control). | 26 bits: about a minute |
| `merged.c` | `merged.py` in C with OpenMP, for widths beyond 40 bits (1494 by default; 14031 and 18015 as second argument). Also prints the number of classes at each excursion height. Identical to `merged.py` up to 40 bits on 1494 and 26 bits on the other two. | N = 40: 8 s; N = 50: 7 min on four cores, 10 GB |
| `results-1494-50.txt` | Output of `/tmp/merged 50` (table 1494, every n from 1 to 50). | |
| `firstrep.py N` | What the first n ticks of an n-bit input can do, exactly: widest row at tick n, largest gain, classes still at width n or more. | N = 33: 20 s |
| `wakeclimb.py N` | Climb tail of the rows at tick n of n-bit inputs against fresh inputs of the same widths. | N = 33: about a minute |
| `wakecover.py N` | Which narrow rows occur as the row at tick n of an n-bit input. | N = 30: 6 s |
| `keepcap.py k ...` | The top model of `../structure-1494/arrival_word.py` with k real cells under the top: allowed pairs of blocks and the fastest cycle. | k = 0, 3, 4, 5: 80 s |

Control used for the entry:

~~~sh
gcc -O2 -o /tmp/excursion claude/review/checks/merged-search/excursion.c
for code in 1494 14031 18015; do
  /tmp/excursion 1 22 $code | sed 's/  */ /g' > /tmp/brute_$code.txt
  python3 -B claude/review/checks/merged-search/merged.py 22 $code | sed 's/ classes=.*counts/ counts/; s/ *\[.*$//; s/  */ /g' > /tmp/merged_$code.txt
  cmp /tmp/brute_$code.txt /tmp/merged_$code.txt && echo "$code: identical"
done
~~~

C version:

~~~sh
gcc -O2 -fopenmp -o /tmp/merged claude/review/checks/merged-search/merged.c
/tmp/merged 50 > /tmp/results-1494-50.txt        # every input below 2^50, table 1494
~~~

## Review of the merging certificate (board, 2026-12-25, entries of 16:28 to 16:31 UTC and the reply)

Codex proposed to bound the number C(n) of column words by counting the nine-tick words that four cells can emit (465).
These files recount that from the number 1494, sharpen it and measure the weights.

| File | What it does | Time |
|---|---|---|
| `strip.py count` | Words of nine ticks that d = 1..4 cells can emit, by brute force (1727, 911, 547, 465), and the exact set of nine-tick windows of column words (436, all among the 465). | 3 s |
| `strip.py real 17` | Every nine-tick window of the column word of every input of 13 to 17 bits, taken from the plain tick, against the 465. | 5 s |
| `strip.py rate 13` | The deterministic automaton of the words d cells can emit: states and exact growth rate for d = 1..13 (needs numpy). | 17 s |
| `strip.py certify` | Exact fractions: a vector f with sum f(next) <= lam * f(state) for 4 cells (29 states, lam = 1.763) and 6 cells (155 states, 1.667); the bound C(n) <= \|U(d-1)\| * K * lam^(n-d+1) against exact counts to 20 bits; where the block form 465^q 3^(4+s) drops below 2^(n-1); periodic rows within n bits are tick-n rows of n-bit strings (n = 8..14). | 32 s |
| `strip.py futures 24 12` | Distinct futures of prefixes and of suffixes of column words (no small-memory description shows up; a cut at 6 letters looks polynomial and is an artifact). | 10 s |
| `strip.py rule` | The gap rule relayed by the 1494 structural thread: checked on every exact window up to 20 ticks; growth rate of the rule together with d cells, d = 1..7. | 15 s |
| `windows.c` | Exact number p(r) of r-tick windows of column words, r up to 30. | 9 s, 1 GB |
| `arrivals.py classes 26` | Weights: entropy of the class of a random n-bit string against log2 of the number of classes; the heaviest class. | 1 s |
| `arrivals.py deep`, `memory` | Exact law of a window of arrivals at a deep column for a random input; how predictable the next arrivals are given the past. | 4 s |
| `climber.py band`, `influence` | The 56-bit and 48-bit record climbers of `notes/1494-budget.md`: the region that repeats under Q's shift, and the first tick at which each input bit changes the width. | 2 s |
| `transfer.py` | Review of the transfer to the other open tables (board, 17:38 to 17:47 UTC): `replay` (Codex's four-cell diagnostic on nine codes), `rates 20358 11` (free cells, d = 1..11), `real 20358 24` (real column words to 24 bits), `windows 20358 15` (exact windows), `responses CODE 13` (exact number of distinct responses y -> F^n(x + 2^n y) by Moore refinement, and Codex's tests through 0..5 extra bits), `words CODE 10` (do two different words of n scanner states ever give the same map), `collatz 22` (the same count for the shortcut Collatz map), `examples`. | 1 s, 10 s, 40 s, 40 s, 5 s, 5 s, 5 s, 1 s |

Limits: all of this is one author's code. The 40-bit and 50-bit results are computations, not proofs, and nothing here is in Lean.
