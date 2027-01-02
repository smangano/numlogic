# Mica development notes

The search starts with A4's eight required edges. For each graph it builds the reachable synchronized image, computes zero-y bounds and tests the greatest simulation, including both flush bits. The quick pass uses a variant of A4-finder-1's one-scan risk profile. A second pass aligns the next x bit with the current y bit and remembers the pending bit when converting back. All returned candidates must pass the ordinary unaligned check.

I tried two ways to repair merges.

* **Scanner stacks.** Compare a proposed quotient with the graph before merging, looking one to three ticks ahead. Count consecutive zero-y edges up to a final x bit of one. A longer run can expose an incompatible merge. Split the first block where the path cannot be followed in the original graph. I tested both global maxima and separate limits for each block and scanner stack.
* **Earlier rounds.** Trace an excessive run back through previous quotient maps and synchronous images. At a failed lift, split by prefix reachability or suffix feasibility. Remember offending bit words across rounds so a change in state numbers cannot hide them.

In local development, 321 produced 9 states and 28 edges. 37550 produced 7 states and 23 edges. A separate check of the printed graphs confirmed the mandatory edges, inequalities and root simulation. Lean validation belongs to the common harness.

Both 13820 and 40554 returned `NONE`. The global two-tick probe reached a 56-bit bound in round 28 and exceeded the 2,400-edge search guard. Both three-tick variants reached the 290-state guard in round 3. Tracing earlier rounds also exhausted graph limits. These guards are heuristic. The misses do not establish impossibility, and observed widths in merged graphs need not occur on actual inputs.
