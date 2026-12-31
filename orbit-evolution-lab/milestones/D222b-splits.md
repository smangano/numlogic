# D2.22b · What did the failed proofs teach the search?

**Guidance helped the search fit examples. It did not recover a bound beyond the controls.** Guided and random splitting both found proofs for 315 and 28706. These are two starting states in one family. The other ten machines defeated all four searches in this trial.

[Wolfram notebook](../wolfram/D222bSplits.nb) · [Rules published before the run](https://github.com/smangano/numlogic/blob/4dfe23bb/orbit-evolution-lab/milestones/D222b-protocol.md) · [Raw measurements](../examples/d2/d222b/report.json) · [Five Lean proofs](../examples/d2/d222b/D222b.lean)

## What counted

The [D2.22a review](D222-baseline.md) left 12 of 30 public replacement tasks after direct methods had proved 18. These machines already have proofs in the repository. Each method received just six scanner rows. It had to construct a separate reader that charges at least one per digit and a nonnegative fee at the end. For some fixed stride of one or two ticks its price must never rise, for **any** input. Then a bound on the first one or two prices bounds the number of bits forever. This is sufficient for repetition. It need not recover a period or the original argument.

[Claude’s proposal](https://github.com/smangano/numlogic/commit/547a3fea) was to let conflicting price requirements choose which bit histories to distinguish. Guided and random splitting both start with the scanner memory. The other controls try arbitrary readers in order of size or remember both the scanner and the last k digits. Every method had 20 seconds per table and the same exact price test. Each stopped at its first checked candidate, its time limit or the end of its proposals through 24 states. A second checker independently reconstructed all five successes as Lean proofs of a ceiling and its consequence.

## Results

Entries give **states / completed readers tried**. A dash means no certificate within the protocol. The viewer gives the per-size counts and distinguishes exhausted proposals from timeouts.

| Table | Guided | Random | Size order | Recent digits |
|---|---:|---:|---:|---:|
| 315 | **5** / 12 | 7 / 38 | — / 74,427 | — / 3 |
| 5022 | — / 231 | — / 253 | — / 66,580 | — / 3 |
| 13814 | — / 240 | — / 250 | — / 79,027 | — / 3 |
| 13815 | — / 202 | — / 250 | — / 77,399 | — / 3 |
| 13820 | — / 177 | — / 250 | — / 96,645 | — / 3 |
| 14247 | — / 202 | — / 253 | — / 78,328 | — / 3 |
| 17169 | — / 231 | — / 250 | — / 91,187 | — / 3 |
| 28706 | 7 / 32 | 15 / 134 | **5** / 52,268 | — / 3 |
| 28935 | — / 193 | — / 249 | — / 81,530 | — / 3 |
| 40338 | — / 181 | — / 253 | — / 133,740 | — / 4 |
| 40374 | — / 247 | — / 253 | — / 102,797 | — / 4 |
| 40554 | — / 207 | — / 253 | — / 137,543 | — / 4 |

* **315 was a warm-up.** Both prices use stride two. The guided reader has as many states as the [prior five-state reader](../examples/d2/D27Ordered.lean) but different transitions. Its canonical enumeration position is 150,770, well beyond the timed prefix. A timed miss gives no minimum-size theorem.
* **28706 is closely tied to 315.** [The old proof](../../lean/SmallMachineReturnCensus.lean#L31-L35) drops the low bit and uses the 315 bound. OEL fitted each reader directly from the rows. Random found a one-tick proof, while guidance and enumeration used two ticks. The family overlap makes this weak evidence of transfer. No method received proof information from 315.
* **No 200-second control was due.** Each guided hit had a matching control hit at the original budget. We now have replacement ceilings on 20 of the 30 public tables across these checkpoints. Two added tasks give **zero** extra tables over the controls in this comparison.

## Why fixing an example can be misleading

In the notebook choose **40338 → Split**. Two ticks send 7 to 13 and 10 to 14. The two inputs together gain a digit. On the three-state reader all end counts cancel and the only change is one extra 1 read in state 2. Every permitted assignment therefore increases the sum of prices. At least one comparison must fail.

Splitting state 2 gives the following two choices of memory. Each entry is the next state for digits 0 and 1. The scanner itself stays fixed.

| State | Before | After |
|---:|---|---|
| 0 | 0, 1 | 0, 1 |
| 1 | 2, 0 | 2, 0 |
| 2 | 0, 2 | 0, 3 |
| 3 | — | 0, 2 |

Now one fewer output ends in state 3. A sufficiently large fee there could repair the **sum**. But add two more comparisons already in the sample, 1 to 5 and 13 to 21. All four final counts cancel again. The total changes in edge counts, in row order, are

```text
(0, +1)   (+1, 0)   (0, +1)   (+1, 0)
```

The outputs gain four digits and no edge count falls. **No price on this particular child can work at stride two.** The example is a selected split, with no claim about other readers. The same replay finds a replacement finite obstruction on the displayed child at the displayed stride in all 12 illustrations, even on machines eventually solved by other readers.

## Where progress stopped

For a descriptive comparison after the run, restrict to the ten common misses and to sizes completed by both split methods on **every** such table. The last shared size is 17. The two methods tried exactly the same number of readers at each included size on each table. Each reader faced both strides.

| On the ten misses, through 17 states | Guided | Random |
|---|---:|---:|
| Readers | 1,674 | 1,674 |
| Reader and stride comparisons | 3,348 | 3,348 |
| Ruled out by one input below 64 | 245 | 1,124 |
| Ruled out by weighted inputs below 64 | 2,453 | 2,119 |
| Reached the all-word solver | **650** | **105** |
| Solver reported infeasible | 643 | 105 |
| Unresolved | 7 | 0 |
| Proof | 0 | 0 |

This is where the apparent sixfold advantage disappears. An absent finite obstruction earns an expensive solver call. It does not imply that the price works on longer words. Across **all** sizes there were 41 unresolved comparisons under guidance and six under random splitting, excluding interrupted readers' unfinished strides. Negative solver answers are computational evidence. Only the successful readers were checked in Lean.

**Decision.** Keep witness-guided splitting as a way to generate small candidate readers. Stop this comparison here. We saw no reason to reward evolution for clearing a finite list of conflicts or to advance to D2.23 on these results. A future proposal would need to explain what information it can learn from the all-word failures. One fixed random trajectory per machine, six related families, and the 24-state checker limit make this weak evidence about other search methods or languages. There was no paid search and no access to the reserve.

## Reproduce and audit

From `orbit-evolution-lab` use the local Python standard library. Only a fresh timed search needs Z3. Lean uses the repository toolchain.

```sh
python3 -B -S d2.py splits
python3 -B -S d2.py splits --audit
python3 -B -S d2.py splits --lean
python3 -B -S -m unittest discover -s tests -p 'test_d222b.py'
# Optional fresh timing, kept separate from the archived trial
python3 -B -S d2.py splits --run > /tmp/D222b-local.json
```

* The [archive checker](../oel/d222b.py) pins the report, checks all prices and verifies the displayed parent obstructions and projections. The audit reconstructs the selected split readers and finite rejection counts without solving any new products. It checks the winning enumeration rank and suffix sizes. Timing and global negative solver answers remain observations. Lean checks use the existing [independent suffix credits](../oel/d27lean.py) and [ceiling theorem](../lean/D222Ceiling.lean).
* The [common fitter](../oel/d222bsplit.py) reuses D2.22a’s integer elimination and D2.13’s live product. A nonnegative combination of input inequalities with positive total width gain and no event losses excludes all allowed prices. Otherwise the solver searches the product for rational fees, positive edge charges at least one, and signed prefix bounds. Multiplying through by a common denominator, then removing a common integer factor from the charges and fees, preserves all comparisons. The earlier eight-unit box remains the default for D2.13.
* The [runner](../oel/d222brun.py) used six local workers, Python 3.15.2 and Z3 4.15.4. Budget enforcement discards late answers. Cleanup can take a few milliseconds. A timeout can leave one completed stride on a partially tested reader. The largest size records the last size started. Exhaustion means the method ran out of proposals, even if a solver call timed out. Random priorities are assigned per parent-child route, so a child of several parents gets several chances. The beam retains at most 12 distinct readers at each size.
* [Prior work, controls and the stopping rule](D222b-protocol.md) were recorded before the trial. The matched-size diagnostic and worked examples explain the result. They did not select winners.
