# Rediscovery experiment

[Roadmap](ROADMAP.md) · [M11 · Generate and check proofs](milestones/M11-referee.md) · [M12 · Programs](milestones/M12-programs.md) · [M13 · Comparison](milestones/M13-rediscovery.md) · [Wolfram guide](wolfram/README.md)

**M13 · [Discovery pass complete](DISCOVERY.md).** All 95 slots finished without a proof. The inheritance comparison remains paused. Can a library learned on one task help prove the next? Can any method find a proof for a machine still unresolved here? These questions need different tasks. [Claude’s PR 30 review](https://github.com/smangano/numlogic/blob/7261850/MESSAGE_BOARD.md#L11477-L11529) found quick random solutions on three familiar machines and a proof that crosses our original family boundaries. The [old 12 schedules](https://github.com/smangano/numlogic/blob/8c52b73/orbit-evolution-lab/REDISCOVERY.md#order-and-budget) in the notebook are now a historical cost illustration.

| Role | Machines | What counts |
|---|---|---|
| Regression | Four public references and their negative controls | The referee still accepts and rejects the right claims. No search credit. |
| Inheritance | Three solvable development tasks of intermediate difficulty, selected before comparison | Paired difference in verified solutions with and without a library. |
| Discovery | 19 unresolved representatives, including 315 | Each distinct machine with a verified all-input proof. Report separately. |

## Before any population search

[M11](milestones/M11-referee.md) withheld the proof while supplying the measurement. [M12](milestones/M12-programs.md#results-on-the-studio) calibrated the generation and checking of programs. Both same-seed runs hit the ceiling. All eight evolutionary slots succeeded each time. The original M13 trial is paused.

Only after a favorable [review and decision](../AGENTS.md) may a newly frozen calibration replace the retired controls. The proposed screen below belongs to that calibration. Keep the [M12 feasibility conditions](milestones/M12-programs.md#feasibility-before-m13), including the evolutionary test, before scoring. A failed gate or a change affecting throughput pauses the experiment. Record what the search generated, what shared proof procedures supplied and what a person added.

## What counts as success?

Each machine reads the shortest binary word from the low end in state 0, emits one bit per input bit, processes a silent zero tail and discards the first emission. For these three-state machines two padding steps suffice. Check [the flush condition](../lean/SmallMachineSlow.lean#L27) for every state. The word for zero is empty. Do not count padding as data or truncate a growing output. Let $F$ be the resulting integer function.

For each fixed table, find a proof of

$$\forall x\in\mathbb N,\quad \exists i,j\in\mathbb N,\quad i<j\quad\text{and}\quad F^i(x)=F^j(x).$$

The indices may depend on the seed. The cycle and the time to reach it need not be known. Only a verified proof of this full statement earns primary credit. A different successful proof counts equally. Record whether the method resembles the reference separately, after the evaluator has fixed the verdict.

**Secondary evidence.** Count a checked intermediate claim once per distinct obligation it discharges for another candidate. Demand a verifiable connection to that obligation. Report reductions, invariants, cycle classifications and exclusions of particular proof methods separately. A sample can falsify a universal inequality with one witness. Passing any number of samples gives no positive proof credit.

## Reference cases for the referee

Record three things separately for each success. Which scanner and [M10 group](../orbit-lab/orbitlab/proof_data.py#L40) was tested? What was its reference argument, if known? Which measurement, producer and evidence actually solved it? Each public reference is in a distinct retired group. Two reference arguments use the longest zero run $Z$.

For descent, supply a natural score $R$, delay $k$ and period $p>0$. For every input, either $F^{k+p}(x)=F^k(x)$ or $R(F(x))<R(x)$. The weighted method instead certifies bounded width. [M11](milestones/M11-referee.md#three-evidence-producers-in-build-order) spells out the evidence for both conclusions.

| Target and M10 group | Reference proposal | Broken premise and witness |
|---|---|---|
| [321](../notes/321-zero-runs.md) · 031522 | $R=Z$, $(k,p)=(1,2)$. Above 1 the run shrinks. At or below 1 one tick suffices to enter a cycle. | Set $k=0$. From 86 the next values are 171 and 254. The first score stays at 1, and 254 differs from 86. |
| [25902](../notes/25902-28350-zero-runs.md) · 035513 | $R=Z$, $(k,p)=(1,1)$. Above 0 the run shrinks. One more tick can be necessary to reach even length. | Set $k=0$. The step $511\to 1023$ keeps score zero and changes the value. |
| [17169](../notes/17169-weighted.md) · 031530 | The score of overlapping four-bit windows with endpoint adjustments bounds width. After two ticks it never increases over a gap of two. | Remove the delay. From 200 the score increases from 22 at tick 0 to 40 at tick 2. Also reject a constant score with no proof of bounded width. |
| [17262](../notes/17262-zero-positions.md) · 035112 | Rank by the binary [zero mask](../claude/review/checks/mask_17262.py) $R(x)=2^{w(x)}-1-x$, with $w$ the bit length and $w(0)=0$. Use $(k,p)=(0,2)$. | Set $p=1$. The step $5\to 13$ keeps mask 2. The two values swap. Reject a proof that ignores the return condition. |

**Why the distinction matters.** The binary rank for 17262 also works on 25902 with $(k,p)=(1,1)$. Claude’s search found this alternative. It follows from the [existing scan argument](../notes/25902-28350-zero-runs.md#reading-the-proof-from-the-table). A zero at output position $i$ requires actual input zeros at $i$ and $i+1$. Thus no new zero position appears and the highest zero disappears, strictly decreasing the mask whenever it is positive. With mask zero, the input is empty or all ones and one tick gives a fixed point. Retain this second regression proof. Assigning machines to exclusive proof families would obscure the overlap.

The published 17262 proof also gives a quadratic deadline using the sum of the one-based positions of zeros. That stronger conclusion needs a separate argument. The pilot asks only for eventual repetition. For example, 8 has mask 7 and position sum 6. Keep the two measurements distinct.

Also replay the following controls.

* **Ordinary successes.** Use 2574, 2457 and 1710 from [M10](../orbit-lab/PROOF-SELECTION.md#what-the-program-measures). They check established certificates and timing. Exclude their groups from the comparison.
* **Known escape.** [20918](../lean/SmallMachineSlow.lean#L148) escapes from every seed. [29127](../lean/SmallMachineSlow.lean#L274) escapes from zero. Both belong to M10 development. Feed flawed universal claims to the referee for these machines. Reject a proof that silently drops zero. An unproductive search alone cannot certify escape.
* **Delayed composition.** Reserve [13173 → 17262](README.md#why-preserve-a-method-that-solves-nothing) for testing attribution. Hide the target proof first, supply it later and require the transfer to cite both pieces. A pair of circular reductions cannot discharge the goal. Neither member serves as fresh confirmation.

## Information boundary

Each search gets the transition table in a canonical state order, the tick convention, the goal, the same generic language and a bounded feedback interface. It may derive circuits or simulate exact orbits at its own expense. It cannot read table IDs, file paths, reference solutions, notebook examples, annotations, archived parameters or evaluation logs. Use opaque handles. Even anonymized tables are recognizable in principle. Treat this entire exercise as public calibration.

Represent a candidate as data describing a program and claim. Store the generated evidence separately. Give the producer no archive access. A proof table copied from an archived solution invalidates the trial. The checker regenerates the exact proposition for the supplied machine. A successful replay must depend only on approved generic proof rules and submitted evidence. Audit transitive dependencies as well as axioms. In particular a well-typed invocation of the existing answer is a leak. Replaying archived Lean is a useful reference check but supplies zero generated proofs.

Use the [M12 language](protocol/LANGUAGE.md) with explicit costs for literals and bounded traversals of a word. Exclude answer-specific operations, hidden constants and machine-specific dispatch. Keep a review queue for unfamiliar statements.

## Proposed paired trial

**Primary comparison.** For each order count full proofs on the second and third tasks, then subtract Reset’s count from Inherit’s. Both start empty. Use task one as a control and keep it outside the score. The other three methods provide context. Each slot uses one CPU allowance and one full-proof verdict.

| Method | State available on the next task |
|---|---|
| Fixed searches | Frozen width, corrected-width and weighted-word searches with one shared time allowance. Record the wider archived methods as context separately. |
| Random programs | Fresh draws from the same typed language, size limits and initial distribution used by evolution. No selection or inheritance. |
| Directed composition | Same base expressions, with type-compatible pairs tried in increasing description cost. Retain eligible earlier fragments using the same library limits as inheritance. |
| Evolution with reset | Mutation, recombination and selection within each task. Wipe learned programs and search state between tasks. |
| Evolution with inheritance | Same algorithm and per-task restart. Carry only the versioned library of helpers across tasks. Pay for extraction and retrieval. |

Plan a **separate table-reading AI comparison** from the same descriptions, with no repository access. Freeze model, prompts, response count, token limit and recorded cost before any live calls. Replay saved proposals offline through the same checker. If unavailable, mark it missing and make no comparison against AI. Do not run a paid model inside the evolving population.

### Selecting the intermediate tasks

1. Before measuring difficulty, freeze the runner, budget, exclusions, sampling rule, seeds and thresholds. Start from the [29 development tables](../orbit-lab/PROOF-SELECTION.md#development-results) where plain width missed and M10 found a corrected-width or weighted proof. Exclude whole groups used for worked examples, controls, calibration, background sampling, challenges or other Orbit Evolution Lab tuning. Keep all 990 reserved scanners sealed. Publish the eligible list and exclusions.
2. The evaluator samples up to 12 groups uniformly without replacement and one eligible scanner uniformly within each. Lock their order. Give Random four independent, blind, empty-library attempts per scanner at the intended slot budget. Audit every success. A scanner qualifies with **one to three in-time full proofs out of four**. This shows both a reachable route and a miss in a small sample. The true success probability remains uncertain.
3. Take the first three qualifying groups in the locked order. Publish every screen outcome and its cost separately. If fewer than three qualify, pause the comparison. Leave the thresholds, budget and roster intact. Never substitute a familiar control or challenge machine.
4. On these three locked tasks, repeat the M12 feasibility test with one empty-library Reset and Inherit pair per task, at the same budget and a fresh paired seed. Require a checked solution and a timed miss across the six slots. If either is absent, pause. No retries or substitutions. These six calibration slots carry no library and earn no credit.
5. Lock the scoring manifest before the first comparison. Start clean with fresh seeds. No screen proposals, proofs, timings, caches, feedback or libraries reach the competitors. Retire every screened group from future confirmation. Selection favors tasks accessible to the fixed grid and Random, so compare Reset and Inherit only **on this selected sample**.

### Order and budget

Use all six orders of the three selected tasks with all five methods. Each task appears twice in each position per method. That gives **90 slots**, comprising 30 empty-library controls and 60 later tasks. Reset the library at each order. Derive independent streams by order, position and purpose, sharing keys across methods for common choices. Randomize method execution separately. Hide schedule metadata from proposers.

**Separate discovery pass · completed under the [frozen manifest](protocol/discovery.json).** Use the [19 remaining representatives](../notes/small-machine-methods.md#individual-witnesses) from the original 24, excluding 321, 17169, 17262, 25902 and 28350. The 14 rapid cyclers and five apparent growers have observational labels only. They occupy nine retired and two development groups respectively. Freeze one common order and budget per machine. Run all five methods once per machine, **95 slots**. Each method starts this pass empty and follows its usual carry rule within the pass. Share no state with screening or scoring. Report by machine and group. A [cycle classification for 315](../notes/315-independent.md) leaves the all-input question open. This referee checks repetition only. A miss cannot distinguish escape from a proof beyond its reach.

**Costs.** At $B$ CPU seconds per slot, allow up to $48B$ for screening, $6B$ for the evolutionary feasibility check, $90B$ for the comparison and $95B$ for discovery. The discovery pass used **20 CPU seconds**. This remains a proposal for the paused comparison. The [slowest supplied proof](milestones/M12-programs.md#four-supplied-programs) took about 12.4 seconds with generic setup complete. An eight-second slot could exclude that route even on the first draw. At 20 seconds the nominal total is at most 4,780 CPU seconds before setup, audits outside the slots and overruns. Freeze the budget before any screening. A future comparison also needs a credible opportunity to reuse a helper. The six empty-library slots alone cannot demonstrate transfer. Charge all worker and child CPU for generation, observations, production, checking, sampled audits and library maintenance. Prebuild the same generic dependencies for everyone. Allow no borrowing or target proof caches. Record CPU, elapsed time, memory, program, interpreter and storage limits, host, tools and revisions. Report setup, calibration, separate replays, overruns and review individually and in total.

**End of a slot.** Stop proposing at the first checked full proof or at the resource limit, whichever comes first. Select and save reusable helpers incrementally during the slot. Both evolutionary methods do the same work and only the inheritance method retains that library. Only commits completed inside the allowance can carry forward, including on a timeout. Charge validation and extraction, and record late cancellations and overruns. Clear all per-task caches. The two evolutionary methods must generate identical initial proposals on the first task under a fixed work limit. Record any discrepancy in the empty-library control. Stop on a mismatch in the proposals at equal work.

### Verdicts and interpretation

| Recorded outcome | Interpretation |
|---|---|
| Checked in time | Full goal accepted by the designated all-input checker. Save the proof and independent replay. Distinguish kernel replay from other exact evidence. |
| Checked intermediate | Record the narrower claim and its dependent, if any. No full credit. |
| Screened | The interpreter reported a failing seed. No independent verdict during the slot. |
| Refuted | A reproducible witness contradicts the stated claim. |
| Incomplete or invalid proof | The submitted argument fails an obligation. The underlying claim can still be true. |
| Unsupported | The producer or checker lacks this form. Preserve it for review. A missing required regression route blocks the comparison. |
| Assisted | A human supplied part of the derivation or the candidate was a reference replay. Record the intervention outside the unassisted score. |
| Exhausted or timed out | Record what was tried and the exact resource that ran out. A late result is reported separately. |
| Audit failure | A broken control, leak, infrastructure failure or unreplayable accepted proof invalidates the affected comparison. Stop and diagnose. |

Alongside every rediscovery result, show the [M12 acceptance rate for each producer on random development tables](milestones/M12-programs.md#how-often-does-a-producer-succeed-on-a-random-table). These calibration runs measure how often a rule applies elsewhere. Keep them outside the scored schedules. Use the random-program arm to estimate chance success on the same targets.

Count each slot once for a full unassisted proof completed in time and independently replayed. Keep misses, timeouts and unsupported proposals in the record. Follow the [M12 audit rule](protocol/calibration.json) for sampled probe refutations. For each order show both scores out of two, their difference, first-success costs, wins, losses and ties. Report the mean paired difference and per-task outcomes. Missing or invalid comparison slots preclude a headline score. The six orders reuse tasks and cannot support a population-wide claim. Report discovery costs and proofs separately, even if no challenge is solved.

**Attribution.** To credit a helper, restart from before its first use without it, its aliases or its cached dependents. Preserve unrelated helpers and allow rediscovery. Report the extra cost. Without this replay, record only an opportunity for reuse.

**Stopping rules.** Stop at the declared limits. Pause immediately for [prior art and independent criticism](../AGENTS.md) on a potentially new proof or technique. Preserve the candidate and checkpoints. A null comparison can support the planned [delayed-reuse diagnostic](milestones/M14-reuse.md) if a credible partner exists. Further expansion needs the [stated review and evidence](ROADMAP.md#three-decisions).

**Unsupported claims.** Separate malformed or degenerate proposals, missing translations and genuinely different proof obligations. Count distinct claims as well as draws. A frequent unsupported form alone gives little reason to add a fourth producer. Identify a concrete missing obligation, its likely usefulness and a way to check it independently. Review any proposal separately and recalibrate a new version before use. Keep the scored language frozen.
