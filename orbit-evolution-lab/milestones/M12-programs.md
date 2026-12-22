# M12 · Let programs invent measurements

[Roadmap](../ROADMAP.md) · Requires [M11](M11-referee.md) · Branch `M12`

[Trace a program edit and check its proof](../PROGRAMS.md) · [Notebook](../wolfram/README.md#read-the-m12-results) · [Measured results](#results-on-the-studio)

**Demonstration.** Generate a program on a binary word, trace its intermediate values, modify a subexpression and submit the resulting claim for proof generation and independent checking. Reproduce the path from the first primitive to the final verdict.

## Deliverables

- A typed program tree for bits, exact integers, words, tuples and predicates. Include literal costs, arithmetic, comparisons, Boolean operations, word cuts, concatenation, conditionals, parameters and calls to previously defined functions. Include a pass over a finite word carrying a tuple of values. Multiple values let a program track both a current quantity and the best so far.
- Generic constructors for statements about ticks, representations, comparisons and sets. Keep the language of programs separate from the supported proof rules. Preserve a precise unverified proposal when its proof form is unsupported.
- A deterministic interpreter with budgets on operations, allocation, call depth and output size. Interpreted data have no access to the filesystem, network, system clock, evaluator or other runs. Record limits as outcomes. Never evaluate arbitrary submitted source.
- Reproducible generation, typed mutation and subtree exchange. Keep random draws and directed combinations runnable without selection. A fragment can survive even when its parent is refuted. Save parents, dependency versions, original and normalized forms, length cost and distinguishing tests.
- A minimal local runner for the [five methods](../REDISCOVERY.md#proposed-paired-trial), including the initial selection policy and accounting for all worker time. Use this version for calibration only on development controls. M13 will add the schedule, restart and independent audit infrastructure around it.

## Feasibility before M13

1. **Declare the bias.** The designers know the four answers. Publish the grammar, the reason for each primitive, the cost of literals and parameters, and which operations came from studying the answers. Freeze the cost model and all bounds before measuring reference sizes.
2. **Measure reachability.** For each reference publish its syntax tree, total cost, a legal sequence of generator actions from scratch and the count of well-typed programs through that cost. Count syntax before simplification, by return type and cost, including the claim parameters. Use a finite grammar with positive node costs and bounded literals. Cross-check the counting recurrence against enumeration at small sizes. Record any pruning separately. A scripted construction proves reachability only.
3. **Measure actual capacity.** On the Studio, time generation, sample refutation, certificate production, checking and library handling separately. Report completed candidates per slot by method and size, including failures. Compare that capacity to the counts above. If enumeration cannot cover the space, label its coverage and measure guided search separately. Exhaustive enumeration is unnecessary for a guided method to succeed.
4. **Test for a floor or ceiling.** Before looking at target outcomes, fix a small set of separate, solvable M10 development controls of varied difficulty and a budget for calibration. Use the same proposal, selection, proof and checking code intended for M13. For the two evolutionary methods together require at least one checked solution and one budget-limited miss on supported controls. Exclude deliberately false claims, known escapes and unsupported forms from this test. If everything succeeds or everything fails, pause, publish the result and revisit difficulty or budget. Retire the calibration cases and log any redesign.
5. **Freeze the next change now.** Publish a manifest and content hashes for both the initial language and the [proposed M15 extension](M15-language.md). Include syntax, semantics, resource charges, generation probabilities, activation condition and tests. Keep the extension disabled during M13 and M14. A later change requires a new protocol and cannot be presented as predeclared.

### How often does a producer succeed on a random table?

Following [Claude’s M11 review](https://github.com/smangano/numlogic/blob/ee0d758/MESSAGE_BOARD.md#L11422-L11466), measure each producer’s background success rate before the trial. Freeze the sample size, random seed, proposal list or distribution per producer and common per-table CPU allowance. Sample uniformly without replacement from valid, silent-tail [M10 development tables](../../orbit-lab/PROOF-SELECTION.md#what-the-program-measures). Exclude groups containing pilot targets or the separate floor and ceiling controls. Keep the 990 reserved scanners sealed.

Use the same tables for each producer. Report the number with at least one full proof checked in time divided by **all sampled tables**. Count each table once per producer. Also report rates split by whether the M10 width check succeeded. It handled 2,792 of 3,135 development tables before exclusions, so the overall rate may hide difficulty on the rest.

Report partial checks such as run contraction alone, unsupported proposals and timeouts separately. They earn no full proof credit. Retire these calibration cases and keep their results out of search and inheritance. The baseline measures how broadly each producer applies under the chosen proposals. The random-program arm on the actual targets measures chance rediscovery.

## Acceptance

- [x] Encode each reference measurement and claim privately and pass it to M11, with its proof withheld. No built-in operation names the required statistic, terminal set, price vector, machine or seed.
- [x] Derive the required reference building blocks using the same production rules as the sampler. Show the configured size and literal limits admit the references. Round-trip trees and replay a fixed mutation history. Reject ill-typed or recursive calls in this version.
- [x] Hold the task data fixed and perturb hidden metadata and reference files. Generated proposals are unchanged. Reject any known solution introduced via imports. Keep valid distinct expressions that merely coincide on samples.
- [x] Publish [per-producer acceptance rates](#how-often-does-a-producer-succeed-on-a-random-table) with numerators, denominators, sampling settings, budgets and the width split.
- [x] Publish counts, timings, control outcomes and both hashes. Stop if a reference cannot be generated or certified in isolation within the proposed limits, calibration fails, or a hidden dependency changes a proposal.

**Handoff to [M13](M13-rediscovery.md).** Publish a go or pause decision before the trial. A reference supplied for timing or found during development counts only as calibration. Actual search performance is still unknown.

**Optional Wolfram view.** Display the tree, types, cost, per-bit accumulator and before/after edit. Compare the number of legal expressions with candidates checked in a slot. Replay a small example and compare every value with a saved interpreter trace.

## Results on the Studio

**Decision · Go to M13 implementation.** All four supplied reference programs were expressible and verified within their individual 30 CPU seconds. Across the evolutionary controls we observed both checked proofs and deadline misses. All six evolutionary wins came from fresh draws. Both libraries started empty on every task, so the run cannot measure transfer. The evidence supports running a comparison. It gives no reason yet to prefer evolution.

We [froze the protocol](https://github.com/smangano/numlogic/commit/bf36892) before measuring reference sizes. [Implementation and saved records](https://github.com/smangano/numlogic/commit/3882e1cd9f88c30188d681809e45de30a2539727) use Python 3.15.2 on the Apple silicon Mac Studio, Darwin 27.2.0, Lean 4.29.0 and Wolfram 15.0.1. The [manifest](../protocol/hashes.json) records SHA-256 digests of the original language (`1f01cfd1185a…`), the [disabled revisit extension](../protocol/revisit.json) (`614d25a96038…`) and calibration settings (`12667a1091d8…`).

### Four supplied programs

| Scanner | Description cost | Typed claims through cost | Isolated CPU ms | Check |
|---|---:|---:|---:|---|
| 17262 | 10 | 43,920 | 52 | Finite |
| 25902 | 25 | 47,468,683,692,028,527 | 57 | Finite |
| 321 | 27 | 2,176,822,810,818,706,402 | 59 | Finite |
| 17169 | 249 | About $6.18\times10^{232}$ | 17,990 | Lean kernel |

See [all trees and derivations](../examples/references.json), [exact counts for every type and cost](../examples/counts.json) and [counting argument](../COUNTS.md). The count includes all claim syntax before simplification. It is an upper limit on the number of useful *distinct* candidates available through that cost. Even the busiest typed method finished only 873 proposals over four slots. It could have covered at most about 1.99% of the smallest reference space if each completion were distinct and cost at most ten. A biased generator can propose a useful little program very early. No exhaustive coverage is needed.

### Twenty development slots

Every method received eight CPU seconds on each control. The fixed width check succeeds on 26 and 198. The fixed grid reaches 5817 with weighted words and 39627 with corrected width. Search code receives only scanner rows, common probes, budget and random settings.

| Method | Started | Finished in time | Full proofs | CPU s including overruns | Late valid proofs |
|---|---:|---:|---:|---:|---:|
| Fixed grid | 195 | 195 | 4/4 | 5.917 | 0 |
| Random programs | 115 | 113 | 2/4 | 28.335 | 2 |
| Directed composition | 875 | 873 | 2/4 | 23.017 | 0 |
| Evolution with reset | 598 | 597 | 3/4 | 26.574 | 1 |
| Evolution with inheritance | 598 | 597 | 3/4 | 26.280 | 1 |

Finished includes failed and unsupported attempts. Every method solved 26 and 198. Both evolutionary methods also solved 39627. On 5817, Random, Reset and Inherit all submitted proofs that passed **after** the deadline. Random did the same on 39627. Directed timed out twice checking unsuccessful proposals. All six overruns earned zero credit. The [slot records](../examples/slots.json) give individual durations, verdicts by cost and CPU by phase. The [raw records](../examples/m12/) include every failure.

**Why timing matters.** The worker processes used 110.123 CPU seconds, including 15.284 seconds of overrun. Checking took 109.297 seconds, including process startup and fresh Lean builds. Before M13, measure the cost of using prebuilt generic dependencies equally across methods. Recalibrate any change affecting throughput. No target proofs may be cached. The 30-second pilot slot remains a proposal.

**Background rates.** On [12 separate random development scanners](../BACKGROUND.md), the frozen weighted proposals verified 9/12, binary ranks 7/12 and counters 0/12. Six counter cases verified only part of the argument. All full successes came from the nine width successes. Three width failures are too few for a reliable rate. These tables and the four feasibility controls are retired from further search and training. No held-out evaluations were opened.

### Verification and failures

The first development run failed a replay check. A repeated expression shared one list in memory. Mutating one occurrence could change another occurrence after copying the list. We discarded that run, fixed replacement to rebuild the selected path and reran every slot under the same frozen settings. [Regression tests](../tests/test_programs.py) now compare edits before and after JSON serialization. The corrected archive reproduces every typed proposal, parent and helper version from the seed and recorded feedback under Python 3.14 and 3.15.2. There was no change to the grammar, sample or limits.

Run from `orbit-evolution-lab/` with fresh output directories.

~~~sh
python3 -B protocol/freeze.py
python3 -B -m unittest discover -s tests -v
python3 -B calibrate.py --out /tmp/oel-m12
python3 -B background.py --out /tmp/oel-background
python3 -B audit_calibration.py --proofs
cd wolfram
/Applications/Wolfram.app/Contents/MacOS/WolframKernel -noinit -noprompt -script test.wls --frontend
~~~

All 54 tests passed. The independent replay checked four supplied references, 14 in-time successes and four late proofs. The corrected reference run used 18.434 CPU seconds, the worker experiment including setup and recording used 111.371, the background sample used 55.701, and the separate audit used 92.838. These total 278.344 CPU seconds, excluding the discarded development run, tests and notebook. Wolfram checked the edit at every prefix, reconciled costs and slot totals and rendered seven views. Live mouse interaction was not tested.

[Reproduction guide](../PROGRAMS.md#replay-and-records) · [Read the notebook](../wolfram/README.md#read-the-m12-results) · [M13 comparison](M13-rediscovery.md)
