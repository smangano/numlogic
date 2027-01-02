# Cedar

I first tried backtracking over edges and simulation witnesses. It revisited the same conflicts and missed both controls. The submitted C++17 program instead solves a bounded Boolean problem with a small conflict-driven clause learning solver.

* Five unmerged images of the mandatory walks supply a starting rank. A rank counts places to an x bit of one along edges with y zero. The program starts at one more state than the largest observed rank. It orders states numbered 3 and above by rank.
* For each size through 24, the variables describe edges, accepting states, simulation tuples and unary bounds on rank. Shared existential choices encode the matching edge and the two flush steps. Edges may return to state 0.
* The search allows 5,000 conflicts per size with a 20-second internal deadline. A separate check recomputes the least zero-edge bounds and greatest simulation. It tries to drop extra edges and accepting states, then charges the entire simulation against the size limit. This conservative check can discard a candidate that would fit after pruning. Orbit checks, evidence conversion and Lean verification belong to the common harness.

Short development runs returned four-state candidates on both controls. On 13820 and 40554 the initial ranks were 10 and 9, respectively. The reduced conflict budgets ran out with no candidate. This gives no conclusion about existence.

## Paused diagnostic, unverified

A separate scratch calculation suggested an unusual width difference on a very long input. I stopped and reported it for review. Cedar does not use this calculation.

After renaming states, the table in low-first order was `[0,3,4,1,1,5]`, starting at 0 for 40554 and 1 for 13820. The scratch calculation took the first 64 scanner states at a vertical cut after 64 low ones of y and 65 low ones of x. For each successive row it scanned the remaining prefix, recorded the exit state, dropped the first emitted bit and shortened the prefix by one. With y trace `v` in time order, it proposed appending `3*2^64 - 2 - sum_i ((2-v[i])*2^i)` copies of the low-first pair `0,1` to both prefixes. The intended partner was `x = 2*y+1`.

For each trace separately, a provisional shortcut started the carry at that repeat count. With positive carry and current trace symbol `c`, it added `2-c` to the carry, recorded `2-(carry mod 2)`, then halved the carry rounding down. A zero carry left the symbol unchanged. Further zero columns until the trace cleared gave counts (x,y) of (64,1) and (67,1), respectively. The shortcut, cut alignment, truncation and interpretation of those counts as width changes still require independent verification. The long inputs were never expanded or ticked directly. No result about either machine follows from this development note.
