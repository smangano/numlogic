# Can direct reduction match 27 states for GSSGGG?

[Claude's critique and proposal](https://github.com/smangano/numlogic/commit/9247866) · [Earlier direct control](../groupings-matched/DIRECT.md) · [Prior art](../../../PRIOR_ART.md#evolving-groupings-on-1494)

Sal approved Claude's state-merging and revised beam controls with an additional transition-redirection arm. The outcome is the smallest **normalized reader state count** encountered that certifies this one public exclusion for machine 1494. Report whether any arm reaches 27 or fewer. Do not infer global minimality or a speed comparison with searches that were never told the target. No historical pattern or benchmark access, including one-bit queries. Do not load any past search ledger or evolved reader. Do not test alternative words. Stop after the fixed runs, on a validation disagreement or on leakage.

## Starting readers

Rebuild the five-fact reference from the scanner and word alone. Independently repeat the earlier beam from the move-only reader, removing its suffix-agreement score entirely. Prefer fewer surviving target paths, then fewer states, then table order. Keep width 16, at most 16 rounds and 15,000 attempts including the base. Finish the first successful round and stop. Retain its smallest winner and the rebuilt reference. If these have the same normalized table, run the reductions just once for that table. Report any beam failure separately. All costs include the move observation, noncanonical endpoints and root. The caps remain 1,024 reader states, 4,096 cut keys and 16,384 intermediate states.

## Permitted edits

- To merge state $u$ into $v$, route every transition entering $u$ to $v$. Use the surviving row and output of $v$. If $u$ was the root, start at $v$. Try both directions. This differs from simply identifying two output labels.
- To redirect one transition, change the destination for one state and one input bit. Allow any different destination.
- Interpret the edited table as a proposed grouping, restore the actual width move by product with the fixed observation, discard unreachable states and minimize. As in the first search a former invalid endpoint can supply a spare grouping value. Rebuild the actual one-step graph. Accept only candidates admitting **no** path labeled $(+1,-2,-2,+1,+1,+1)$. Each retained reader must be valid on all nonnegative integers. Intermediate raw tables inside a compound proposal are never retained or claimed as certificates.

## Fixed comparison per distinct start

1. **Merge.** Inspect every directed state pair and take the smallest strictly improving valid result. Stop at a local minimum. Use deterministic enumeration once and three shuffled orders with seeds 1, 2 and 3. Break ties by first encounter.
2. **Merge and redirect.** Repeat with the union of all directed pairs and every one-transition redirect. The same strict improvement and tie rules apply.
3. **Allow detours.** Starting from the same unedited table, run 16 bounded walks with seeds 0–15. Each gets 250,000 proposals in batches of up to 1,000. Draw edits uniformly from the union above. Half of the proposals use one edit, a quarter two and the rest three. Apply each compound proposal to the current raw table before normalization. Prefer the smallest strict improvement found in each batch. When none is found, prefer an unseen equal-size reader, permitting occasional larger steps to cross a barrier. Keep the best valid result, cap detours at 16 states above the best and restart from the best after 12 batches without improvement. Keep a visited set per walk. Size ties among strictly improving offers use first encounter. No access to the old 27-state solution.

The greedy arms are finite by strict decrease. For all arms stop a worker and report incompleteness if it exceeds one hour. Freeze the code and seeds before running the target. Preserve starts, accepted histories, attempted counts, per-round digests and worker timings. Check on unrelated controls before launch. Use the existing native normalization and product for speed. Independently reconstruct retained moves, graphs and reported costs in Python and kernel-check each distinct arm minimum and the initial reference in Lean. No substitution of runners-up or extra trials after looking.

## Interpretation

The [standard minimization problem](https://embedded.cs.uni-saarland.de/publications/iccad15.pdf#page=3) requires covering the specified input/output behavior. Here auxiliary labels may change on valid inputs. Preserving the single path exclusion under the exact scanner graph is the objective. The old beam gave priority to exact suffix information. On its saved log the parent of the successful reader ranks fourth even by path count and state count alone. Removing that term still allows other parents into the beam. A second 66-state result would not show that every targeted method requires 66 states.

A result above 27 is a failure of these schedules to match a known size, not a proof of an evolutionary advantage. A result at or below 27 establishes direct recovery with the target supplied. In neither case does it answer what a search without a target can discover. Stop for independent review before extending any unexpected finding.
