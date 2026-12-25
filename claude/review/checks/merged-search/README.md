# Merged search by columns (copy-flip tables 1494, 14031, 18015)

Checks for the board entries of 2026-12-25, 10:14 UTC and after (bad-cop thread). Run everything from the repository root.

| File | What it does | Time |
|---|---|---|
| `merged.py N [CODE]` | Exhaustive search over the inputs below 2^N, one class of inputs at a time. A class is the set of n-bit inputs with the same column word (the scanner states entering column n at ticks 0 to n); its members have the same rows from tick n on. Prints the largest excursion H(n), the number of classes and the number of inputs by excursion height. | N = 34: 40 s; N = 40: 6 min, about 0.5 GB |
| `excursion.c` | The same table input by input (control). | 26 bits: about a minute |
| `merged.c` | `merged.py` in C with OpenMP, for widths beyond 40 bits (1494 by default; 14031 and 18015 as second argument). Also prints the number of classes at each excursion height. Identical to `merged.py` up to 40 bits on 1494 and 26 bits on the other two. | N = 40: 8 s; N = 50: 7 min on four cores, 10 GB |
| `results-1494-50.txt` | Output of `/tmp/merged 50` (table 1494, every n from 1 to 50). | |
| `firstrep.py N` | What the first n ticks of an n-bit input can do, exactly: widest row at tick n, largest gain, classes still at width n or more. | N = 33: 20 s |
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

Limits: all of this is one author's code. The 40-bit and 50-bit results are computations, not proofs, and nothing here is in Lean.
