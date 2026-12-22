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

**Decision · Pause the original M13 trial.** The four supplied measurements all checked. In both runs, Reset and Inherit each solved every development control. The [frozen rule](../protocol/calibration.json) requires at least one success and one deadline miss between them. All eight evolutionary wins per run came from fresh draws. Every library started empty. These controls show that the proof machinery works, but cannot tell us whether inheritance helps.

**What changed.** We retained the [original results](../examples/v1/), [settings](../protocol/v1/) and [attempts at 8c52b73](https://github.com/smangano/numlogic/tree/8c52b735672ea606b67072740701b6c4a87c7985/orbit-evolution-lab/examples/m12). The original run scored Random 2/4 and both evolutionary methods 3/4. [Claude’s timing check](https://github.com/smangano/numlogic/blob/7261850/MESSAGE_BOARD.md#L11520-L11529) moved Random’s result on 39627 inside the deadline, a tie at 3/4. There is no reliable advantage here.

After [Claude’s review](https://github.com/smangano/numlogic/blob/7261850/MESSAGE_BOARD.md#L11477-L11529) we [froze a revised plan](https://github.com/smangano/numlogic/commit/580fa21021a070efe62ff39b8a7c782f1895b109) before measuring again. We expanded 12 probes to 50, [screened failed proposals](../PROGRAMS.md#how-a-probe-failure-is-handled) with a random audit and [prebuilt five generic Lean modules](../WEIGHTED.md). Every accepted proof received a fresh check. The [language and extension hashes](../protocol/hashes.json) stayed fixed. The new calibration hash starts with `1c8825503ff9`. We used Python 3.15.2 on the Apple silicon Mac Studio, Darwin 27.2.0, Lean 4.29.0 and Wolfram 15.0.1.

### Four supplied programs

Each reference received 30 CPU seconds after common setup. The first run was primary. The repeat used the same seeds and controls to measure timing sensitivity.

| Scanner | Description cost | Typed claims through cost | Primary CPU ms | Repeat CPU ms | Check |
|---|---:|---:|---:|---:|---|
| 17262 | 10 | 43,920 | 50 | 50 | Finite |
| 25902 | 25 | 47,468,683,692,028,527 | 58 | 56 | Finite |
| 321 | 27 | 2,176,822,810,818,706,402 | 60 | 58 | Finite |
| 17169 | 249 | About $6.18\times10^{232}$ | 12,287 | 12,362 | Lean kernel |

See [all trees and derivations](../examples/references.json), [exact counts](../examples/counts.json) and the [counting argument](../COUNTS.md). Even if every Directed completion in the primary run were a distinct program costing at most ten, it could cover at most 13.2% of that smallest reference space. These are counts of syntax before simplification.

**A second route for 25902.** [The regression test](../tests/test_screening.py) reproduces Claude’s Random draw 27 with seed 1203. It flips each input bit, reads the resulting zero mask and tests delay one, period one. The finite checker closes a product of 28 states. The [existing scanner argument](../REDISCOVERY.md#reference-cases-for-the-referee) explains why this works. A single machine can admit both a counter proof like 321 and a mask proof like 17262. This replay earns no search credit.

### Twenty development slots per run

Each method received eight CPU seconds per control, with the same four seeds as before. The fixed grid solves 26 and 198 by width, 5817 by weighted words and 39627 by corrected width. The search receives only rows, probes, budget and random settings.

| Method | Primary completed / started | Repeat completed / started | Solved in each run | Primary CPU s | Repeat CPU s |
|---|---:|---:|---:|---:|---:|
| Fixed grid | 195 / 195 | 195 / 195 | 4/4 | 1.049 | 1.066 |
| Random | 115 / 115 | 115 / 115 | 4/4 | 10.001 | 10.124 |
| Directed | 5,794 / 5,796 | 5,801 / 5,803 | 2/4 | 22.021 | 22.279 |
| Reset | 1,480 / 1,480 | 1,480 / 1,480 | 4/4 | 5.488 | 5.538 |
| Inherit | 1,480 / 1,480 | 1,480 / 1,480 | 4/4 | 5.491 | 5.450 |

Completed includes screened, refuted and unsupported proposals. Both times Directed ran out of time on 5817 and returned a valid proof too late on 39627. Neither counts. The [primary archive](../examples/m12/) and [timing repeat](../examples/timing-repeat/) include every attempt. [Slot summaries](../examples/slots.json) report CPU by phase and verdicts by cost. The runs have identical seeds and overlapping histories, so they give no independent statistical replication.

| CPU seconds | Primary | Repeat |
|---|---:|---:|
| Shared generic setup | 5.030 | 4.959 |
| Reference suite and demonstration | 12.720 | 12.788 |
| 20 slots including dispatch and recording | 45.887 | 46.308 |
| Worker CPU within those slots | 44.050 | 44.456 |
| Checking within worker CPU | 34.287 | 34.661 |
| Overrun within worker CPU | 4.922 | 5.199 |

Worker CPU includes child processes. The original run spent 109.297 of 110.123 worker CPU seconds checking. Typed completions rose from 2,180 to 8,869 in the primary run. Several things changed together, including the probes used for selection. Some slots end early on success. These observations do not isolate a speedup for any single optimization.

**Independent checks.** In each run, 3,317 supported programs failed a probe in time for screening. The separate random stream selected 34 for immediate independent replay and skipped 3,283 subprocesses. The final audit checked all 3,317 seeds against M11. Every witness agreed. It also rebuilt the four references, 18 in-time solutions and one late solution from scratch. No cached target evidence was used.

**Where the language stopped.** The primary run recorded 5,516 unsupported completions. The [audit](../audit_calibration.py) assigns each to the first applicable row. Distinct trees count syntax across machines. Repeated attempts and common histories contribute to the draw counts.

| Reason | Draws | Distinct trees |
|---|---:|---:|
| Translated weighted claim with an inconclusive producer | 5 | 3 |
| Local helper definition outside the translator | 1,481 | 669 |
| General predicate | 246 | 135 |
| Zero period or gap | 62 | 46 |
| Other expressions without an exact translation | 3,722 | 2,917 |

The repeat added seven draws and six distinct trees to the last category. A translation gap could reflect an invalid parameter, an equivalent expression or an entirely different obligation. Check those possibilities before designing another producer.

**Background rates.** The [cold rerun on 12 separate development scanners](../BACKGROUND.md) again gave weighted 9/12, binary 7/12 and counter 0/12. Six counter cases verified only part of the argument. All full successes came from the nine width successes. The three width failures provide little information about that group. Retire the calibration and background cases. The 990 reserved tables stayed sealed.

### Verification and failures

The original development run exposed a shared-list mutation bug. We discarded it, rebuilt only the selected path and reran every slot. [Tests](../tests/test_programs.py) compare edits before and after JSON serialization. The two revised archives reproduce typed draws, edits and helper versions under Python 3.14 and 3.15.2. The [screening tests](../tests/test_screening.py) also cover a corrupted audit decision and a late disagreement.

Run from `orbit-evolution-lab/` with fresh output directories. The two audit commands below replay the committed archives. Use `--directory` with the new output paths to check a new calibration.

~~~sh
python3 -B protocol/freeze.py
python3 -B -m unittest discover -s tests -v
python3 -B calibrate.py --out /tmp/oel-m12-primary
python3 -B calibrate.py --out /tmp/oel-m12-repeat
python3 -B background.py --out /tmp/oel-background
python3 -B audit_calibration.py --proofs
python3 -B audit_calibration.py --directory examples/timing-repeat --proofs
cd wolfram
/Applications/Wolfram.app/Contents/MacOS/WolframKernel -noinit -noprompt -script test.wls --frontend
~~~

All 60 tests passed. Wolfram checked the edit at every prefix, reconciled costs and slot totals and rendered seven views. Live mouse interaction was outside these tests. The notebook reports the primary decision and labels the original planner historical.

**Next decision.** The [revised M13 proposal](M13-rediscovery.md) separates regression, a comparison on solvable intermediate tasks and discovery on 19 unresolved machines. It requires review and recalibration. No M13 scores have been collected.

[Reproduction guide](../PROGRAMS.md#replay-and-records) · [Read the notebook](../wolfram/README.md#read-the-m12-results) · [M13 comparison](M13-rediscovery.md)
