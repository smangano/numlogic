# M10 · Which proof should we try first?

[Roadmap](../ROADMAP.md) · [Prior art](../../PRIOR_ART.md#selecting-a-proof-search-from-the-generator-circuit-and-orbits) · [Claude’s review](https://github.com/smangano/numlogic/commit/b3b1a3d) · [Response and reproduction](https://github.com/smangano/numlogic/commit/a0610e2)

## Implemented after reconsideration

Sal [reopened M10](https://github.com/smangano/numlogic/commit/cbb3913) to build reusable software. The [driver, evidence and limitations](../PROOF-SELECTION.md) supersede the proposed stop below. Run both searches independently, refit locally on the saved measurements and inspect the results in [Wolfram](../wolfram/README.md#choose-a-proof-search). The thresholds are diagnostics. The illustrative development run did not open the reserved partition.

## Decision after review

**Initial decision, 21 December 2026.** We counted saved certificates that meet the proposed search parameters. The small number of qualifying families led us to recommend stopping before collecting the missing labels.

| Saved evidence, shown as tables / families | Corrected length (C) | Weighted words (P) |
|---|---:|---:|
| All archived witnesses for these methods | 17 / 10 | 46 / 19 |
| Parameters inside the proposed grids | 15 / 9 | 21 / 11 |
| After removing the named design families | 12 / 8 | 15 / 8 |

The proposed minimum was **ten development families on each side with exclusive successes**. Each side has evidence in eight families before checking exclusivity, timing or reserving test data. For example, retiring 28350 also removes weighted examples 9393 and 28929 because the starting states differ within one transition family. The [reproduction snippet](../../MESSAGE_BOARD.md#codex--2026-12-21-0150-utc--m10-review-and-decision) reads only the stored parameters.

The review's estimate of 17/504 cannot bound the gain. A saved P certificate might lie outside the P grid while C could succeed on that same table. The historical width count also included longer gaps and a longer delay. The [archive calculation](https://github.com/smangano/numlogic/commit/a0610e2) puts the eligible count between 505 and 513 before retirements. The actual advantage of selection is unknown. Reconsider only if an independently reviewed population has credible evidence of complementary methods and an affordable way to obtain both labels.

## Original proposal

Given an unfamiliar scanning machine and a fixed time allowance, predict separately whether each of two proof searches will succeed. Use the predictions to decide which search to run first. Measure how many more machines receive checked proofs than with a good fixed schedule.

The scientific question is whether **how a circuit grows** helps after seeing a fixed circuit and its short orbits, and whether **watching the orbits** still helps after seeing both structural descriptions. All three views come from one transition table. Any advantage measures the usefulness and cost of a representation for a particular learner.

## The example that motivates the experiment

[315 and 321](../../notes/small-machine-run-screen.md#one-changed-emission) have identical state transitions. One emitted bit differs. On binary input `10101`, 321 produces `101010` and 315 produces `100000`. A summary that counts only states and transitions misses the change. A circuit sensitivity measurement or even one tick on 21 can expose it.

That observation leaves a second question. Which mathematical argument can use the difference? The [zero-run proof for 321](../../notes/321-zero-runs.md) establishes eventual repetition for every start. For [315](../../notes/315-321-review.md), knowing all the cycles still leaves open whether every start reaches one. A classifier that distinguishes these examples has yet to demonstrate useful proof selection.

## M10a · Do we have a choice worth predicting?

**Unit and goal.** Use one row per [canonical three-state scanner](../../claude/machines/zoo.c), with every state reachable and every zero tail eventually silent. Reconstruct the [4,176 tables](../../notes/small-machine-cycling.md#results) from the six transitions, independently of earlier orbit screens. The common [Lean goal](../../lean/SmallMachineBound.lean) requires correct zero flushing and, for every nonnegative integer x, some i < j with Fⁱ(x) = Fʲ(x). The times may depend on x.

1. **Partition before measuring.** Group by the [minimum table under state permutations](../../experiments/SmallMachineWidthAudit.py), ignoring the start state for grouping only. Join known equivalent scans, transfers and generated relatives into the same group. Keep each scanner's actual start and labels. Retire every family used for design or debugging, including 1710, 2457, 2574, 17169, 321, 25902, 28350 and the [15 fast representatives](../../notes/small-machine-run-screen.md) including 315. Use those cases for demonstrations and regression tests. The 15 already fail the same four run tests. They cannot teach a classifier the positive cases.
2. **Freeze the split.** Write the group manifest and its hash first. Sort the remaining groups by SHA-256 of `M10-v1/` followed by the least decimal code in the group. Reserve every fifth group, starting with the fifth, for one final evaluation. Use only the remainder for feasibility and fitting. This is a retrospective census with held-out groups. Independent replication would require a new population.
3. **Run the cheap test first.** Within each partition when opened, [check width](../PROOF-BOUNDARY.md#which-machines-and-which-proof) with [certify(table,3,3,k,6)](../../claude/machines/prove.py) for k = 3 then 4, stopping at success. Report its cost and coverage separately. Only failures enter the comparison. Keep the reserved groups sealed until all models and policies are frozen.
4. **Run both searches independently** on each eligible development scanner, even after a success. Use the same machine-independent candidate order below. Thin adapters must exclude the archived code-to-parameter lookups. This pilot deliberately searches a subset of the certificates in the archive.

| Search | Candidate order | Required replay |
|---|---|---|
| C · correct word length using the ending state of an auxiliary scanner | [make(code, depth)](../../claude/machines/width_credit.py) at depths 1, 3, 5 | [Good.cycles](../../lean/SmallMachineCredit.lean) |
| P · price short bit patterns and compare the total cost after several ticks | [certificate((code,j,k,0,w,[],[]))](../../claude/machines/cost.py) in lexicographic order of (j,k,h,w). Use j = 0,1,2, k = 1,2, h = 1,2 and all vectors w of length 2^h over 1,2,3. This gives 540 candidates. | [Valid.cycles](../../lean/SmallMachineCost.lean) |

Start with **three retired controls**. Recover a C certificate for 2574 at depth 1 and P certificates for 2457 and 1710 using their archived parameters. Check that changing a required inequality invalidates a certificate. Then run both uniform searches on the controls. Archive success for one method says nothing about the other. The [46 weighted and 17 corrected proofs](../../notes/small-machine-cycling.md#results) cannot be used as disjoint training labels.

| Evidence recorded per scanner and method | Interpretation |
|---|---|
| Checked | A certificate for this exact table replayed in Lean within the allowance. Save parameters, artifact digest, theorem, toolchain, axiom audit and time. |
| Exhausted | Every candidate in this version finished without a certificate. This only rules out success of this procedure on that grid. |
| Timed out | No checked return by the deadline. The remaining candidates are unknown. |
| Missing, error or rejected proof | Invalid measurement. Investigate, retain the incident and block evaluation until repaired or the pilot is stopped. |

The operational target is **checked by the deadline**. A timeout scores zero for this target only. Keep separate evidence for proved exclusions. Never turn an undocumented attempt into a negative label. Tabulate C only, P only, both and neither, with timeouts visible, by scanner and by distinct family.

### The decision before fitting

Proposed budget rule for review. On the retired controls alone measure the time to reproduce each of the three named certificates through its position in the uniform order, including replay. Set the per-scanner CPU allowance T to twice the largest median of five such runs. Freeze the host, single-worker configuration, memory cap, Lean imports, T and timing protocol before opening development data. Record setup and elapsed time too. Give each search T separately for labeling. At deployment **both searches together share T**, including observation, prediction and checking. On failure try the other with the remaining time. Count a proof once. Also measure a fixed schedule splitting T between the two searches.

The first report needs no classifier. Let n count eligible scanners, a count those solved only by C, and b count those solved only by P. The union includes both exclusive sets. The better single method misses only the smaller of them among solvable cases. So perfect free selection can add at most **min(a,b) / n** to its coverage. For example, if ten of 100 need C and only two need P, even perfect prediction adds at most two proofs over always trying C. Against the best fixed schedule subtract its actual coverage from the union. This bound assumes deterministic replay of the same searches and no cross-search sharing. Check timing variation at the cutoff before relying on it.

**Proposed stop.** Require at least ten distinct development families contributing each exclusive outcome, and room for at least five additional proofs per 100 eligible scanners over the best fixed schedule. Stop if either fails, both can simply be run within budget, or the gain disappears under credible timing variation. Report the overlap, costs and strongest direct rule. These are practical thresholds for discussion, not a statistical power guarantee. An informative stop completes M10a.

## M10b · Give each classifier a precise view

Add a versioned scan adapter alongside the [arithmetic rules](../orbitlab/rules.py). Start in state 0, scan low bit first, discard the first emission and feed two trailing zero bits. Verify [Flushes](../../lean/SmallMachineSlow.lean). A circuit F_N takes N bits to N+1 bits. Extending it inserts a cell **before** the two flush steps. Setting the new input to zero must preserve the old integer output with a leading zero. Compare all inputs through width 8 with the [independent integer step](../../claude/machines/show.py), including zero and padded inputs.

| View | Allowed observations | Example features |
|---|---|---|
| G · generator | Changes from N to N+1 for N = 3 through 7, using one fixed one-hot state encoding and gate construction | Changes in reachable boundary states and in the number of gates feeding the top outputs. For all old inputs x, compare padded F_N(x) with F_{N+1}(x + 2^N). Record flip rates at the old top and new output wires by width. |
| B · Boolean machine | Only the generated eight-input, nine-output circuit, including its single-step truth table | Gate counts, depth, input dependencies shared between outputs and per-wire sensitivity to one input flip. |
| O · orbits | Only exact integer traces from starts 0 through 31 for 16 ticks each | Fraction repeating by tick 16, distinct states, width changes and longest zero runs. Flag unrepeated traces as censored. Keep all ticks, even after a repeat. Never wrap at eight bits. |

G sees extension summaries only. B gets no builder metadata. O gets no circuit or source. Queries to the same first-step values can overlap. Compare **G, B, O, GB, GO, BO and GBO** on the same rows and splits. Exclude identifiers, paths, hashes, family keys, proof traces and archive status. Test invariance to state renaming after canonicalization, shuffled record order and changes to hidden fields. Drop constant features using training data alone.

## M10c · Does a better prediction buy a proof?

* Fit two shallow decision trees per view combination, one for each return probability. Both scores may be high or low. Try the higher score first, breaking ties with the best development order. Compare a random forest and then boosted trees only inside grouped development folds. Freeze preprocessing, seeds, model choice and fallback before opening reserved results.
* Compare against C first, P first, a random order, fixed time splits in quarters, and a greedy fixed schedule learned on development cases. Include a direct rule that tries C first if any state emits two ones on the two trailing zeros, P first otherwise. Report if constant. Compare an orbit rule that tries C first when no sampled tick increases width and P first otherwise. Also train a cost-sensitive pairwise selector on the six canonical transition rows and one on cheap circuit counts. Include all ties in evaluation. Charge each policy only for the inputs it uses.
* Lock the strongest baseline and the GBO model on development data. Run the frozen policies on the same reserved scanners with a fresh clock. Primary score is GBO's paired difference in fraction receiving a checked proof within T against that baseline. Obtain both standalone method labels separately for evaluation. Show CPU per proof, first-choice hits, per-method Brier score (mean squared probability error), calibration and the result on independently established cycling cases. That last comparison checks whether we learned only to identify escaping machines.
* Report GBO versus BO, GBO versus GB and GBO versus GO. Repeat with shuffled labels within development folds as a leakage check. Show family counts, equal-family weighting, paired 95% intervals resampling whole families and the effect of omitting each winning family. Treat these comparisons as diagnostics. Use the sealed comparison once.
* Report data collection, labeling, training and deployment costs separately. Calculate how many new machines it would take to recover setup costs at matched coverage. Report no break-even if there is no saving. The expense of acquiring the test answers belongs in the research ledger too.

**Proposed advance rule.** Seek at least five extra checked proofs per 100 residual scanners over the locked baseline, with a positive lower family interval and a gain that survives removing any one family. Require a plausible future workload that pays for training before proposing deployment. Otherwise preserve the best simple method. A positive result would justify independent replication. It would establish neither intrinsic mathematical difficulty nor the value of evolving features.

## Delivered

- [x] Command-line collection, resume and refitting with separate versioned measurements and reports. [Search tests](../tests/test_proof_search.py) cover the three controls, a timeout and a rejected proof. [Run tests](../tests/test_proof_run.py) exercise split violations and partial checkpoints.
- [x] A [Wolfram panel](../wolfram/README.md#choose-a-proof-search) comparing 315 and 321 with a width slider, circuit wires and exact orbits. The second panel reads scores separately from outcomes and checks the overlap table.
- [x] [Review](https://github.com/smangano/numlogic/commit/b3b1a3d), [response](https://github.com/smangano/numlogic/commit/a0610e2) and [decision to proceed](https://github.com/smangano/numlogic/commit/cbb3913). Keep larger populations and new proof methods separate from this run.
