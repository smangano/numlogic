# Rediscovery experiment

[Roadmap](ROADMAP.md) · [M11 · Generate and check proofs](milestones/M11-referee.md) · [M12 · Programs](milestones/M12-programs.md) · [M13 · Comparison](milestones/M13-rediscovery.md) · [Wolfram guide](wolfram/README.md)

**Pilot design.** The [M11 referee](milestones/M11-referee.md#calibration-results) and [M12 development calibration](milestones/M12-programs.md#results-on-the-studio) passed. No population comparison has run. Trial budgets below remain proposed settings. Finalize and hash the protocol before the comparison. The published answers on this page belong to the independent evaluation materials. [Claude’s review and our reply](https://github.com/smangano/numlogic/blob/ddd962c/MESSAGE_BOARD.md#L11356-L11416) motivate the revised trial.

## Before any population search

The first experiment tests whether the lab can **rediscover useful measurements and combine them with shared proof procedures**. The proof procedures are part of the supplied mathematics. Record which parts the search invents, which the software derives and which a person supplies. Success here would leave the invention of new proof methods as a separate question.

1. [M11](milestones/M11-referee.md) starts with a proposed measurement. **Withhold the proof.** Generate evidence from the scanner and candidate alone, then check it independently. Change a premise and demand a counterexample. Damage only the evidence and demand rejection without declaring the claim false. Apply each procedure to a second machine.
2. [M12](milestones/M12-programs.md) withholds the measurement too. Check that the generator can construct the references, measure the cost of producing and checking evidence, and calibrate on separate development tasks. Freeze both the search language and the proposed future extension.
3. Only then run [M13](milestones/M13-rediscovery.md). If a whole family lacks an automatic proof route, stop and report the gap. A smaller trial requires its own revised design. Preserve unsupported proposals for later review.

## What counts as success?

Each machine reads the shortest binary word from the low end in state 0, emits one bit per input bit, processes a silent zero tail and discards the first emission. For these three-state machines two padding steps suffice. Check [the flush condition](../lean/SmallMachineSlow.lean#L27) for every state. The word for zero is empty. Do not count padding as data or truncate a growing output. Let $F$ be the resulting integer function.

For each fixed table, find a proof of

$$\forall x\in\mathbb N,\quad \exists i,j\in\mathbb N,\quad i<j\quad\text{and}\quad F^i(x)=F^j(x).$$

The indices may depend on the seed. The cycle and the time to reach it need not be known. Only a verified proof of this full statement earns primary credit. A different successful proof counts equally. Record whether the method resembles the reference separately, after the evaluator has fixed the verdict.

**Secondary evidence.** Count a checked intermediate claim once per distinct obligation it discharges for another candidate. Demand a verifiable connection to that obligation. Report reductions, invariants, cycle classifications and exclusions of particular proof methods separately. A sample can falsify a universal inequality with one witness. Passing any number of samples gives no positive proof credit.

## Reference cases for the referee

The four targets belong to different retired groups under the [M10 grouping rule](../orbit-lab/orbitlab/proof_data.py#L40). Those groups track scanner relationships. For this trial **321 and 25902 count as one proof family** because both reference arguments use the longest binary zero run $Z$. Classify the tasks before seeing results. A method that discovers an alternative proof still earns credit in the assigned family.

For descent, supply a natural score $R$, delay $k$ and period $p>0$. For every input, either $F^{k+p}(x)=F^k(x)$ or $R(F(x))<R(x)$. The weighted method instead certifies bounded width. [M11](milestones/M11-referee.md#three-evidence-producers-in-build-order) spells out the evidence for both conclusions.

| Target and M10 group | Reference proposal | Broken premise and witness |
|---|---|---|
| [321](../notes/321-zero-runs.md) · 031522 | $R=Z$, $(k,p)=(1,2)$. Above 1 the run shrinks. At or below 1 one tick suffices to enter a cycle. | Set $k=0$. From 86 the next values are 171 and 254. The first score stays at 1, and 254 differs from 86. |
| [25902](../notes/25902-28350-zero-runs.md) · 035513 | $R=Z$, $(k,p)=(1,1)$. Above 0 the run shrinks. One more tick can be necessary to reach even length. | Set $k=0$. The step $511\to 1023$ keeps score zero and changes the value. |
| [17169](../notes/17169-weighted.md) · 031530 | The score of overlapping four-bit windows with endpoint adjustments bounds width. After two ticks it never increases over a gap of two. | Remove the delay. From 200 the score increases from 22 at tick 0 to 40 at tick 2. Also reject a constant score with no proof of bounded width. |
| [17262](../notes/17262-zero-positions.md) · 035112 | Rank by the binary [zero mask](../claude/review/checks/mask_17262.py) $R(x)=2^{w(x)}-1-x$, with $w$ the bit length and $w(0)=0$. Use $(k,p)=(0,2)$. | Set $p=1$. The step $5\to 13$ keeps mask 2. The two values swap. Reject a proof that ignores the return condition. |

The published 17262 proof also gives a quadratic deadline using the sum of the one-based positions of zeros. That stronger conclusion needs a separate argument. The pilot asks only for eventual repetition. For example, 8 has mask 7 and position sum 6. Keep the two measurements distinct.

Also replay the following controls.

* **Ordinary successes.** Use 2574, 2457 and 1710 from [M10](../orbit-lab/PROOF-SELECTION.md#what-the-program-measures). They check established certificates and timing. They never count among the four targets.
* **Known escape.** [20918](../lean/SmallMachineSlow.lean#L148) escapes from every seed. [29127](../lean/SmallMachineSlow.lean#L274) escapes from zero. Both belong to M10 development. Feed flawed universal claims to the referee for these machines. Reject a proof that silently drops zero. An unproductive search alone cannot certify escape.
* **Delayed composition.** Reserve [13173 → 17262](README.md#why-preserve-a-method-that-solves-nothing) for testing attribution. Hide the target proof first, supply it later and require the transfer to cite both pieces. A pair of circular reductions cannot discharge the goal. Neither member serves as fresh confirmation.
* **Continuing challenge.** Keep [315](../notes/315-independent.md) out of the scored pilot. A cycle classification gives no automatic answer to the all-input question.

## Information boundary

Each search gets the transition table in a canonical state order, the tick convention, the goal, the same generic language and a bounded feedback interface. It may derive circuits or simulate exact orbits at its own expense. It cannot read table IDs, file paths, reference solutions, notebook examples, annotations, archived parameters or evaluation logs. Use opaque handles. Even anonymized tables are recognizable in principle. Treat this entire exercise as public calibration.

Represent a candidate as data describing a program and claim. Store the generated evidence separately. Give the producer no archive access. A proof table copied from an archived solution invalidates the trial. The checker regenerates the exact proposition for the supplied machine. A successful replay must depend only on approved generic proof rules and submitted evidence. Audit transitive dependencies as well as axioms. In particular a well-typed invocation of the existing answer is a leak. Replaying archived Lean is a useful reference check but supplies zero generated proofs.

The first search language should express variable-length measurements such as simultaneous counters using a bounded traversal of the input. Include generic numeric and Boolean operations, slicing, tuples, branching and function composition. Keep typed parameters and small literal costs explicit. Exclude answer-specific operations, hidden constants and machine-specific dispatch. Candidate programs may propose unfamiliar statements. Keep a review queue for those the current referee cannot express.

## Proposed paired trial

**Primary comparison.** Does carrying a library into a new proof family increase the number of families solved? Count the first three slots of each schedule, one per family. For each schedule subtract the reset score from the inheritance score. Both start empty, so report the first slot as a control and show positions two and three separately. The fourth slot measures within-family transfer only. Discard its library before the next schedule.

| Method | State available on the next task |
|---|---|
| Fixed searches | Frozen width, corrected-width and weighted-word searches with one shared time allowance. Record the wider archived methods as context separately. |
| Random programs | Fresh draws from the same typed language, size limits and initial distribution used by evolution. No selection or inheritance. |
| Directed composition | Same base expressions, with type-compatible pairs tried in increasing description cost. Retain eligible earlier fragments using the same library limits as inheritance. |
| Evolution with reset | Mutation, recombination and selection within each task. Wipe learned programs and search state between tasks. |
| Evolution with inheritance | Same algorithm and per-task restart. Carry only the versioned library of helpers across tasks. Pay for extraction and retrieval. |

Plan a **separate table-reading AI comparison** from the same descriptions, with no repository access. Freeze model, prompts, response count, token limit and recorded cost before any live calls. Replay saved proposals offline through the same checker. If unavailable, mark it missing and make no comparison against AI. Do not run a paid model inside the evolving population.

### Order and budget

Use all six orders of the three families. Play each row twice, first with **Z = 321** and then with **Z = 25902** as the zero-run representative. In each schedule, the unused zero-run machine comes fourth. For example, A with 321 gives 321 → 17169 → 17262, then 25902. The second machine using the same statistic can never influence a primary result.

| Order | First | Second | Third | Fourth, transfer only | Paired search seed |
|---|---|---|---|---|---|
| A | Z | 17169 | 17262 | Other zero-run machine | 11 |
| B | Z | 17262 | 17169 | Other zero-run machine | 12 |
| C | 17169 | Z | 17262 | Other zero-run machine | 13 |
| D | 17169 | 17262 | Z | Other zero-run machine | 14 |
| E | 17262 | Z | 17169 | Other zero-run machine | 15 |
| F | 17262 | 17169 | Z | Other zero-run machine | 16 |

Each family appears four times in each primary position. The paired schedules share the row seed. Derive independent streams by task position and purpose, with identical keys across methods for shared choices. Hide schedule metadata from proposal programs. A search seed controls random choices and differs from an integer input to the scanner. Randomize execution of the methods independently of task order. Never carry state between schedules.

| Proposed allocation | Slots | CPU seconds at 30 per slot |
|---|---:|---:|
| Primary · 5 methods × 6 orders × 2 representatives × 3 families | 180 | 5,400 |
| Transfer · 5 methods × 6 orders × 2 representatives × 1 task | 60 | 1,800 |
| Total for one pass | 240 | 7,200 |

**Cost and balance.** The proposed two CPU hours cover local search. The change buys balanced family exposure at the price of losing repeated trials per order. The 12 schedules share tasks and random streams. They are paired observations, with no estimate of independent replication. The notebook can price extra passes for planning only. Freeze any change in pass count and publish its new seeds before use.

Use the [Studio reference timings](milestones/M12-programs.md#four-supplied-programs) as a first estimate. Confirm those costs in the final M13 driver before running the comparison. Record CPU, wall time, memory, program size, interpreter step and storage limits, host, tools and revisions. Charge all worker and child CPU for proposals, observations, proof generation, checking and library maintenance within the slot. No borrowing unused time. Prebuild the same generic dependencies for all methods. Derive no shared cache from target proofs. Report setup, calibration, separate audit replays, overruns and external review both separately and in total. CPU allowance alone cannot predict elapsed time.

**End of a slot.** Stop proposing at the first checked full proof or at the resource limit, whichever comes first. Select and save reusable helpers incrementally during the slot. Both evolutionary methods do the same work and only the inheritance method retains that library. Only commits completed inside the allowance can carry forward, including on a timeout. Charge validation and extraction, and record late cancellations and overruns. Clear all per-task caches. The two evolutionary methods must generate identical initial proposals on the first task under a fixed work limit. Record any discrepancy in the empty-library control. Stop on a mismatch in the proposals at equal work.

### Verdicts and interpretation

| Recorded outcome | Interpretation |
|---|---|
| Checked in time | Full goal accepted by the designated all-input checker. Save the proof and independent replay. Distinguish kernel replay from other exact evidence. |
| Checked intermediate | Record the narrower claim and its dependent, if any. No full credit. |
| Refuted | A reproducible witness contradicts the stated claim. |
| Incomplete or invalid proof | The submitted argument fails an obligation. The underlying claim can still be true. |
| Unsupported | The producer or checker lacks this form. Preserve it for review. A missing reference route blocks the comparison. |
| Assisted | A human supplied part of the derivation or the candidate was a reference replay. Record the intervention outside the unassisted score. |
| Exhausted or timed out | Record what was tried and the exact resource that ran out. A late result is reported separately. |
| Audit failure | A broken control, leak, infrastructure failure or unreplayable accepted proof invalidates the affected comparison. Stop and diagnose. |

Alongside every rediscovery result, show the [M12 acceptance rate for each producer on random development tables](milestones/M12-programs.md#how-often-does-a-producer-succeed-on-a-random-table). These calibration runs measure how often a rule applies elsewhere. Keep them outside the scored schedules. Use the random-program arm to estimate chance success on the same targets.

Publish every slot. For each paired schedule show both scores out of three, their difference, first-success costs, wins, losses and ties. Publish the mean paired difference over complete schedules and each family's results. Report fourth-slot success separately by direction (321 to 25902 or the reverse), whether the earlier attempt succeeded, and whether it contributed a helper. The fourth task can inherit from all three earlier tasks. To test the role of the earlier zero-run helper, replay from before its first use without that helper, its aliases and its cached dependents. Preserve unrelated helpers, allow rediscovery and report the extra cost separately. Without that comparison report a transfer opportunity only. Never add that slot to the primary count.

Count a slot once if a full unassisted proof passed in time and survived audit. Keep unsuccessful slots and their costs in the denominator. Record all unsupported proposals, including tasks with no compatible proposals. An invalid comparison or missing slot prevents a headline score. Four public machines cannot establish generalization or justify a population-wide significance claim.

**Decision.** If the comparison is valid, replay candidate contributions from before their first use. If everything fails, locate the first broken link among expressibility, generation, checking and combination. A valid null comparison can still motivate the single planned [delayed-reuse diagnostic](milestones/M14-reuse.md) if helpers with compatible partners exist. Further expansion needs the [stated review and evidence](ROADMAP.md#three-decisions).
