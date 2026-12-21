# Rediscovery experiment

[Roadmap](ROADMAP.md) · [M11 · Referee](milestones/M11-referee.md) · [M12 · Programs](milestones/M12-programs.md) · [M13 · Comparison](milestones/M13-rediscovery.md) · [Wolfram guide](wolfram/README.md)

**Design for review.** No runs or outcomes yet. All numbers below are proposed settings. Finalize and hash the protocol before the comparison. The published answers on this page belong to the independent evaluation materials.

## What counts as success?

Each machine reads the shortest binary word from the low end in state 0, emits one bit per input bit, processes a silent zero tail and discards the first emission. For these three-state machines two padding steps suffice. Check [the flush condition](../lean/SmallMachineSlow.lean#L27) for every state. The word for zero is empty. Do not count padding as data or truncate a growing output. Let $F$ be the resulting integer function.

For each fixed table, find a proof of

$$\forall x\in\mathbb N,\quad \exists i,j\in\mathbb N,\quad i<j\quad\text{and}\quad F^i(x)=F^j(x).$$

The indices may depend on the seed. The cycle and the time to reach it need not be known. Only a verified proof of this full statement earns primary credit. A different successful proof counts equally. Record whether the method resembles the reference separately, after the evaluator has fixed the verdict.

**Secondary evidence.** Count a checked intermediate claim once per distinct obligation it discharges for another candidate. Demand a verifiable connection to that obligation. Report reductions, invariants, cycle classifications and exclusions of particular proof methods separately. A sample can falsify a universal inequality with one witness. Passing any number of samples gives no positive proof credit.

## Reference cases for the referee

The four targets belong to different retired groups under the [M10 grouping rule](../orbit-lab/orbitlab/proof_data.py#L40). Each row has an exact argument in the repository and a small counterexample to a tempting alteration. Let $Z$ be the longest run of zeros in the ordinary binary word.

| Target and group | What a correct argument can use | Required negative check |
|---|---|---|
| [321](../notes/321-zero-runs.md) · 031522 | $Z(F(x))\le\max(Z(x)-1,1)$. Once $Z\le1$, one further tick reaches the cycle set. | From 16, tick 3 is 86 and tick 5 is 254. The claim that the two-cycle begins by tick 3 fails. |
| [25902](../notes/25902-28350-zero-runs.md) · 035513 | $Z(F(x))\le\max(Z(x)-1,0)$. An all-ones word can still need one tick to reach even length. | From 16, tick 4 is 511 and tick 5 is 1023. Zero-free does not mean fixed. |
| [17169](../notes/17169-weighted.md) · 031530 | A score with overlapping four-bit windows and signed endpoint adjustments bounds width. At every tick from 2 onward the score two ticks later is no greater. | From 200 the score increases from 22 at tick 0 to 40 at tick 2. Reject removing the delay. Also reject a constant score presented without a boundedness argument. |
| [17262](../notes/17262-zero-positions.md) · 035112 | Sum $i+1$ over zeros at positions $i$ from the low end. It falls strictly outside the set with every even position set. A separate argument proves repetition inside. | Both 5 and 13 cost 2 and map to each other. Reject strict descent wherever cost is positive. |

Also replay the following controls.

* **Ordinary successes.** Use 2574, 2457 and 1710 from [M10](../orbit-lab/PROOF-SELECTION.md#what-the-program-measures). They check established certificates and timing. They never count among the four targets.
* **Known escape.** [20918](../lean/SmallMachineSlow.lean#L148) escapes from every seed. [29127](../lean/SmallMachineSlow.lean#L274) escapes from zero. Both belong to M10 development. Feed flawed universal claims to the referee for these machines. Reject a proof that silently drops zero. An unproductive search alone cannot certify escape.
* **Delayed composition.** Reserve [13173 → 17262](README.md#why-preserve-a-method-that-solves-nothing) for testing attribution. Hide the target proof first, supply it later and require the transfer to cite both pieces. A pair of circular reductions cannot discharge the goal. Neither member serves as fresh confirmation.
* **Continuing challenge.** Keep [315](../notes/315-independent.md) out of the scored pilot. A cycle classification gives no automatic answer to the all-input question.

## Information boundary

Each search gets the transition table in a canonical state order, the tick convention, the goal, the same generic language and a bounded feedback interface. It may derive circuits or simulate exact orbits at its own expense. It cannot read table IDs, file paths, reference solutions, notebook examples, annotations, archived parameters or evaluation logs. Use opaque handles. Even anonymized tables are recognizable in principle. Treat this entire exercise as public calibration.

Represent a candidate as data describing a program, claim and evidence. The checker regenerates the exact proposition for the supplied machine. A successful replay must depend only on approved generic proof rules and submitted evidence. Audit transitive dependencies as well as axioms. In particular a well-typed invocation of the existing answer is a leak. Replaying archived Lean is a useful reference check but supplies zero generated proofs.

The first search language should express variable-length measurements such as simultaneous counters using a bounded traversal of the input. Include generic numeric and Boolean operations, slicing, tuples, branching and function composition. Keep typed parameters and small literal costs explicit. Exclude answer-specific operations, hidden constants and machine-specific dispatch. Candidate programs may propose unfamiliar statements. Keep a review queue for those the current referee cannot express.

## Proposed paired trial

**Primary comparison.** With the same evaluator and task order, does access to a library built on previous tasks raise the number of verified targets per four-task sequence? Each sequence starts from an empty learned library. No state passes between independent trials.

| Method | State available on the next task |
|---|---|
| Fixed searches | Frozen width, corrected-width and weighted-word searches with one shared time allowance. Record the wider archived methods as context separately. |
| Random programs | Fresh draws from the same typed language, size limits and initial distribution used by evolution. No selection or inheritance. |
| Directed composition | Same base expressions, with type-compatible pairs tried in increasing description cost. Retain eligible earlier fragments using the same library limits as inheritance. |
| Evolution with reset | Mutation, recombination and selection within each task. Wipe learned programs and search state between tasks. |
| Evolution with inheritance | Same algorithm and per-task restart. Carry only the versioned library of helpers across tasks. Pay for extraction and retrieval. |

Run a **separate table-reading AI comparison** from the same descriptions, with no repository access. Freeze model, prompts, response count, token limit and recorded cost before any live calls. Replay saved proposals offline through the same checker. If unavailable, mark it missing and make no comparison against AI. Do not run a paid model inside the evolving population.

### Order and budget

Use the four orders below. They put each target in each position once, and each ordered pair of distinct targets next to one another once. Use random seeds 11, 23 and 47 for every order. Derive task-specific streams from the same keys across methods. A seed indexes a search, distinct from a machine’s starting integer.

| Order | First | Second | Third | Fourth |
|---|---:|---:|---:|---:|
| A | 321 | 25902 | 17262 | 17169 |
| B | 25902 | 17169 | 321 | 17262 |
| C | 17169 | 17262 | 25902 | 321 |
| D | 17262 | 321 | 17169 | 25902 |

**Starting envelope.** Five local methods × four orders × three seeds × four targets = 240 task slots. At 30 CPU seconds per slot this budgets 7,200 CPU seconds, or two CPU hours. This is a proposed ceiling on charged search time, not an elapsed-time forecast. Report preflight, setup, independent audits, any overruns and external review separately and in total. Identical deterministic repeats measure timing variation only.

Before freezing, time reference submissions on the Studio. If checking a known answer alone exceeds the slot, repair the interface or revise the entire schedule before starting. Record the final CPU, wall, memory, candidate size, interpreter step and storage limits, host, toolchain, seeds and software revisions. Charge all worker and child CPU including observation, checking and library maintenance to that task. No borrowing unused time from other tasks. Prebuild the same generic dependencies for all methods. Derive no shared cache from target proofs. Randomize method execution order independently of the four task orders.

**End of a slot.** Stop proposing at the first checked full proof or at the resource limit, whichever comes first. Select and save reusable helpers incrementally during the slot. Both evolutionary methods do the same work and only the inheritance method retains that library. Only commits completed inside the allowance can carry forward, including on a timeout. Charge validation and extraction, and record late cancellations and overruns. Clear all per-task caches. The two evolutionary methods must generate identical initial proposals on the first task under a fixed work limit. Report positions two through four separately since only those can benefit from inheritance.

### Verdicts and interpretation

| Recorded outcome | Interpretation |
|---|---|
| Checked in time | Full goal accepted by the designated all-input checker. Save the proof and independent replay. Distinguish kernel replay from other exact evidence. |
| Checked intermediate | Record the narrower claim and its dependent, if any. No full credit. |
| Refuted | A reproducible witness contradicts the stated claim. |
| Incomplete or invalid proof | The submitted argument fails an obligation. The underlying claim can still be true. |
| Unsupported | The checker cannot handle the proposed form. Preserve it for review. |
| Exhausted or timed out | Record what was tried and the exact resource that ran out. A late result is reported separately. |
| Audit failure | A broken control, leak, infrastructure failure or unreplayable accepted proof invalidates the affected comparison. Stop and diagnose. |

Publish every slot. For each order and seed report the paired difference in checked target count, wins, losses, ties and first-success cost. Show the per-target matrix, tasks receiving no compatible proposals, earlier helpers actually used and costs including failures. Count one success per target per slot regardless of the number of proofs. The twelve sequences repeatedly use the same four families. They cannot establish generalization or justify a population-wide significance claim.

**Decision.** If the comparison is valid, replay candidate contributions from before their first use. If everything fails, locate the first broken link among expressibility, generation, checking and combination. A valid null comparison can still motivate the single planned [delayed-reuse diagnostic](milestones/M14-reuse.md) if helpers with compatible partners exist. Further expansion needs the [stated review and evidence](ROADMAP.md#three-decisions).
