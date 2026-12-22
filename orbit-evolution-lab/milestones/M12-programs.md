# M12 · Let programs invent measurements

[Roadmap](../ROADMAP.md) · Requires [M11](M11-referee.md) · Branch `M12`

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

- [ ] Encode each reference measurement and claim privately and pass it to M11, with its proof withheld. No built-in operation names the required statistic, terminal set, price vector, machine or seed.
- [ ] Derive the required reference building blocks using the same production rules as the sampler. Show the configured size and literal limits admit the references. Round-trip trees and replay a fixed mutation history. Reject ill-typed or recursive calls in this version.
- [ ] Hold the task data fixed and perturb hidden metadata and reference files. Generated proposals are unchanged. Reject any known solution introduced via imports. Keep valid distinct expressions that merely coincide on samples.
- [ ] Publish [per-producer acceptance rates](#how-often-does-a-producer-succeed-on-a-random-table) with numerators, denominators, sampling settings, budgets and the width split.
- [ ] Publish counts, timings, control outcomes and both hashes. Stop if a reference cannot be generated or certified in isolation within the proposed limits, calibration fails, or a hidden dependency changes a proposal.

**Handoff to [M13](M13-rediscovery.md).** Publish a go or pause decision before the trial. A reference supplied for timing or found during development counts only as calibration. Actual search performance is still unknown.

**Optional Wolfram view.** Display the tree, types, cost, per-bit accumulator and before/after edit. Compare the number of legal expressions with candidates checked in a slot. Replay a small example and compare every value with a saved interpreter trace.
