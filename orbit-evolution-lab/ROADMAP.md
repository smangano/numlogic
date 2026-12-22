# Orbit Evolution Lab roadmap

[Project guide](README.md) · [First experiment](REDISCOVERY.md) · [Wolfram integration](wolfram/README.md) · [Research decision](../notes/orbit-evolution-lab.md#after-claudes-independent-review)

**Current objective.** Build on [Shawn and Terry Ligocki’s Busy Beaver proof system](https://github.com/sligocki/busy-beaver/blob/8c498b4604c471f5a43a1318e96cb024aa5ffe3d/Code/Macro/Proof_System.py#L1079-L1146). Let a program recognize a repeated pattern on one orbit, prove a rule for a whole family of words and save the rule as an operation that later proofs can call. Start with [one known law on 13820](milestones/M15-run-laws.md). The long-term question is whether the library lets an evolving population build arguments that would otherwise be out of reach.

**Why these stages?** [Syntax-guided synthesis and Syndicate](../PRIOR_ART.md#orbit-evolution-lab) give precedents for proposing expressions, checking them and using counterexamples or invariants to improve them. The [M11 calibration](milestones/M11-referee.md#calibration-results) establishes proof generation for four supplied measurements. The later question is whether preserving a helper that has yet to solve anything changes what the search can prove after a new operation is available.

## Milestones

Numbers continue after [Orbit Lab M10](../orbit-lab/PROOF-SELECTION.md) so each implementation has a distinct repository branch. Each brief defines its deliverable, checks and handoff. The Wolfram views are planned alongside them. A missing view never blocks a mathematical verdict or the next experiment. M11 passed its controls. M12 verified every reference but hit a ceiling on its development tasks. The M13 discovery pass ended with zero proofs. The first scored cross-task comparison is on hold.

| Milestone | Question answered at handoff | Depends on | Status |
|---|---|---|---|
| [M11 · Proof generation and checking](milestones/M11-referee.md) | Can shared procedures generate and independently verify evidence for unseen submissions? | Existing proofs | [Implemented](milestones/M11-referee.md#calibration-results) |
| [M12 · Candidate programs](milestones/M12-programs.md) | Can proposals reach the checker in budget, and can our controls distinguish methods? | M11 | [Ceiling reached](milestones/M12-programs.md#results-on-the-studio) |
| [M13 · Rediscovery](milestones/M13-rediscovery.md) | Does inheritance help on intermediate tasks? Can any method prove an unresolved case? | M11–M12 | [Discovery complete](DISCOVERY.md) · comparison paused |
| [M14 · Recover four known proofs](milestones/M14-regeneration.md) | Can the same search recover all four proofs from scanner rows alone? | M13 diagnostic | [Four verified](milestones/M14-regeneration.md#what-happened) |
| [M15 · Discover and reuse run-length laws](milestones/M15-run-laws.md) | Can a Busy Beaver style search recover a law on 13820 and use it after a restart? | M14 review | [Preliminary screen complete](milestones/M15-translation-screen.md) · Review pending |
| [M16 · Fresh families](milestones/M16-transfer.md) | Does the method transfer to previously unseen groups of machines? | M15 review | Conditional |
| [M17 · Evolving fitness](milestones/M17-feedback.md) | Can new training problems, learned features and evolved scoring programs improve verified yield? | M16 evaluation protocol | Conditional |
| [M18 · Long runs](milestones/M18-campaign.md) | Can larger populations accumulate useful methods reliably without continuous AI assistance? | Reviewed evidence and measured costs | Conditional |

## Three decisions

### 1. Can we observe discovery? · M11–M13

1. **Test proof generation.** Begin with the weighted certificate generator for 17169 and the finite-state mask argument for 17262. Keep more expressive proposals available. The same [induction procedure](REFEREE.md#how-the-run-induction-works) found the auxiliary bounds for both 321 and 25902.
2. **Test the budget.** [M12](milestones/M12-programs.md) publishes program counts, reachable constructions, measured verification costs and development controls. Freeze the initial language and the exact content of one possible expansion before M13.
3. **Compare methods.** Use the [rediscovery protocol](REDISCOVERY.md). Retain the four worked examples as regression checks. After review and recalibration, compare reset and inheritance on three intermediate tasks, with all six orders. The separate [19-machine pass](DISCOVERY.md) is complete. Its stopping rule rules out an automatic rerun. A verified alternative proof counts. A missing required regression proof suspends the comparison.

**Handoff.** Publish the complete comparison including misses and costs. If the measurement fails, repair it before interpreting results. If the measurements work, look for a reusable contribution worth replaying. A successful rediscovery alone says little about what transfers.

### 2. Can discoveries accumulate? · M14–M15

**M14.** The [regeneration test](milestones/M14-regeneration.md) recovered four proofs with two missing reader families. [Review](https://github.com/smangano/numlogic/commit/33e5e51) also ruled out the proposed low-bit transfers on the twelve open representatives within the tested limits. The four proofs alone provide no evidence about inheritance.

#### From observations to reusable proof rules

**Before building M15.** After [Claude’s first comparison](https://github.com/smangano/numlogic/commit/9c14bc7), a [screen on seven fast representatives](milestones/M15-translation-screen.md) found only one family with three or more independently variable lengths. On 13815 and 40374 the four-run sample fits two copies of a simpler change. [Independent review](https://github.com/smangano/numlogic/commit/58e9e80) should assess whether any rule gives leverage when a run vanishes or the orbit enters the pattern. Stop here if the richer description merely repeats the local shifts. The separate merger test remains confined to known 13820 examples. The implementation below stays on hold.

The [Ligockis’ simulator](../PRIOR_ART.md#orbit-evolution-lab) recognizes familiar arrangements of tape blocks, proves rules about their lengths and uses earlier rules in new arguments. OEL will adapt that sequence to whole-word scanners. A scanner reads one finite binary word per tick, resets its state and discards the first output bit. The tape simulator’s time units and conclusions about halting do not carry over.

| Stage | OEL deliverable | Test before advancing |
|---|---|---|
| **M15A · Recognize** | Find three visits to the same arrangement of runs at equal intervals on one orbit. Infer the change in lengths. | Compare this producer with matching across seeds and direct enumeration. Give each only the six scanner rows and common bounds. |
| **M15B · Prove** | Infer minimum lengths and congruence conditions, then check the rule for all allowed lengths. | A trace may keep the total length constant. Verify both parameters independently and reject a false change with a concrete input. |
| **M15C · Preserve** | Index checked rules by scanner, pattern and conditions. Keep narrower rules, their evidence and their origins even with zero immediate reward. | Rebuild the index after a restart. Two complementary rules should jointly cover a domain neither covers alone. |
| **M15D · Compose** | Let a separate consumer use saved rules as proof steps. Check each intermediate condition and cite the exact premises. | Derive a twelve-tick result from two six-tick steps. Reject an illegal second step and a missing premise. |

For example, starting at **16,383**, ticks 1, 7 and 13 have a single zero between runs of ones. The outside lengths go from **(13, 1)** to **(7, 7)** to **(1, 13)**. The machine also returns to this pattern between these visits. Looking only at successive returns can miss the six-tick rule. The [M15 design](milestones/M15-run-laws.md#the-busy-beaver-producer) explains how the lab will recognize it and where the shortcut must stop.

**Handoff.** Stop after 13820. Report all three producers’ observations, coverage, costs and replay results. If a simpler producer is better, use it as the baseline. A dependency in a proof demonstrates use. Testing whether storage helped requires a separate comparison with access to the rule removed and rediscovery permitted. [Review requested](https://github.com/smangano/numlogic/commit/e34a6b5).

#### Candidate next steps after review

1. **Repeat a rule safely.** Generalize two uses to a variable number. On 13820, recover the [known slide lemma](../lean/SmallMachine13820Six.lean#L41-L48). Prove the conditions before every application, the elapsed ticks and the exact exit into a short run. Compare against repeated single applications. Count shortened simulations separately from new mathematical conclusions.
2. **Combine different rules.** Freeze the earlier library. A new proof may call checked rules, reconcile their domains and handle boundary cases. Require an acyclic list of dependencies and independent replay. For 13820 the [three short-run exits](../lean/SmallMachine13820Six.lean#L22-L39) illustrate why one translation alone cannot settle all inputs.
3. **Test a gain before scaling.** Withhold a candidate rule, aliases and dependent caches. Allow fresh proofs and retries at equal total cost. Compare against the best direct search. Only then consider transfer on fresh families. An inductive rule that calls itself on smaller inputs would require its own base case, decrease proof and separate checker review.

Each step needs its own decision. This sequence follows [Ligocki’s distinction between using proved rules and induction](https://www.sligocki.com/2022/06/14/counter-induction.html#inductive-rules-vs-meta-rules). No new machine search is scheduled.

**Earlier comparison on hold.** [Delayed reuse](milestones/M14-reuse.md) and [language growth](milestones/M15-language.md) retain their original checkpoints, protected nominations, matched continuations and two-phase stopping rule. The revised milestones satisfy neither the activation condition nor either phase of that experiment. Keep the [frozen extension](protocol/revisit.json) disabled.

### 3. Is it worth scaling? · M16–M18

**M16** tests whether a way of *finding* or *combining* rules transfers. A law tied to six specific rows needs fresh evidence on a different machine. **M17** can evolve the choice of patterns, conditions or combinations to try next. Reward additional checked coverage and contributions to later proofs, with a separate record of cost and failed attempts. **M18** scales only after interruption, independent replay and cost checks. A single independently useful theorem can justify investigation even if average performance is flat.

**Separate benchmark to consider later.** [Nashida’s classification](../PRIOR_ART.md#what-the-reader-is-allowed-to-see) could supply known answers about whether a particular numerical ranking exists for maps with specified affine branches. Establish the hypotheses on any proposed test population and obtain independent review first. Keep this separate from the scanner repetition pilot and its scores.

**Handoff.** Report results by difficulty and family, the new mathematical capabilities, regressions, and the best simpler alternative. Each change that uses evaluation feedback requires fresh groups for the next confirmation. There is no automatic progression to a larger run.

## What persists across phases

| Record | Contents | Rule |
|---|---|---|
| Problem | Exact transition rules, input domain, goal, representation, family and split | The evaluator alone sees hidden labels and relatedness metadata. |
| Program | Typed expression, parents, dependencies, language version and cost | Preserve both the original expression and any simplified form. |
| Claim | Assumptions, quantified conclusion, obligations and supporting evidence | A candidate can submit an unfamiliar claim for later review. |
| Library | Reusable executable helpers and checked lemmas with explicit domains | Keep compatible versions callable. Log every attempted use. |
| Protected collection | Reviewer, reasons, predicted partner, date, snapshot and release history | At most 12 protected helpers at a time. Sal controls release. Retain the program and dependencies in the archive after release. |
| Failure archive | Counterexamples, unsupported forms, resource limits and errors | A single failed proposal never rules out an entire method. |
| Experiment | Frozen manifests, costs, checkpoints, random states, checker versions, audit and outputs | Make a result independently replayable without the live search process. |

**Who does what.** The local driver records the search proposal, the evidence generated from it and the independent verdict separately. Mathematica is the main workbench for examining cases, comparing outcomes, inspecting proof dependencies and preparing nominations. Reviewers may suggest new mathematics, recorded separately from unassisted discoveries. The default loop requires no paid AI calls.

## Delivery convention

1. Start each implementation from updated `main` on its own branch, `M11`, `M12` and so on. Keep this project under `orbit-evolution-lab/`. Share existing mathematical modules under [lean/](../lean/README.md). Keep the old driver and its saved runs readable.
2. Supply a local command, a small offline example and tests including negative cases. Develop the corresponding notebook view from saved records. Verify it against the command-line record before relying on it. Publish any outstanding visualization work separately. Keep computation out of the front end and prefer `neo` when additional CPUs are justified.
3. In the milestone brief record actual commands, commit, environment, measured cost, acceptance evidence, failures and decision. Link the evidence in the tracker. Push the branch and open a PR against `main` for review. Sal merges.
4. Apply the [research rules](../AGENTS.md) at each new direction or potentially novel finding. Check the relevant prior art, request independent criticism on the board and resolve objections before substantive work. Tracking a future option here does not approve it.
