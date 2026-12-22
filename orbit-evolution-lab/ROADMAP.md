# Orbit Evolution Lab roadmap

[Project guide](README.md) · [First experiment](REDISCOVERY.md) · [Wolfram integration](wolfram/README.md) · [Research decision](../notes/orbit-evolution-lab.md#after-claudes-independent-review)

**First deliverable.** Start with a measurement and an anonymous scanner. Generate a certificate with the archived proof withheld. Have an independent checker replay it, break one premise and show exactly where the argument fails. Demonstrate this before building a population.

**Why these stages?** [Syntax-guided synthesis and Syndicate](../PRIOR_ART.md#orbit-evolution-lab) give precedents for proposing expressions, checking them and using counterexamples or invariants to improve them. The [M11 calibration](milestones/M11-referee.md#calibration-results) establishes proof generation for four supplied measurements. The later question is whether preserving a helper that has yet to solve anything changes what the search can prove after a new operation is available.

## Milestones

Numbers continue after [Orbit Lab M10](../orbit-lab/PROOF-SELECTION.md) so each implementation has a distinct repository branch. Each brief defines its deliverable, checks and handoff. The Wolfram views are planned alongside them. A missing view never blocks a mathematical verdict or the next experiment. M11 passed its controls. M12 verified every reference but hit a ceiling on its development tasks. The M13 discovery pass ended with zero proofs. The first scored cross-task comparison is on hold.

| Milestone | Question answered at handoff | Depends on | Status |
|---|---|---|---|
| [M11 · Proof generation and checking](milestones/M11-referee.md) | Can shared procedures generate and independently verify evidence for unseen submissions? | Existing proofs | [Implemented](milestones/M11-referee.md#calibration-results) |
| [M12 · Candidate programs](milestones/M12-programs.md) | Can proposals reach the checker in budget, and can our controls distinguish methods? | M11 | [Ceiling reached](milestones/M12-programs.md#results-on-the-studio) |
| [M13 · Rediscovery](milestones/M13-rediscovery.md) | Does inheritance help on intermediate tasks? Can any method prove an unresolved case? | M11–M12 | [Discovery complete](DISCOVERY.md) · comparison paused |
| [M14 · Recover four known proofs](milestones/M14-regeneration.md) | Can the same search recover all four proofs from scanner rows alone? | M13 diagnostic | [Four verified](milestones/M14-regeneration.md#what-happened) |
| [M15 · Preserve run-length laws](milestones/M15-run-laws.md) | Can OEL recover an intermediate law on 13820 and use it after a restart? | M14 review | Design for review |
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

**M15.** [Learn a law about runs of bits](milestones/M15-run-laws.md) from scanner rows alone. Compare proposals from observed orbits with direct enumeration. Preserve each checked law, including partial coverage. After a restart require a checked consequence that cites the original laws and respects their conditions. Use 13820 as the only development control. [Review requested](https://github.com/smangano/numlogic/commit/216af35).

**Handoff.** Stop after that control. Report discovery, verified coverage, preservation and actual use separately. Even a successful replay leaves open whether keeping earlier laws improves a later search. Review the result before choosing another experiment.

**Earlier comparison on hold.** [Delayed reuse](milestones/M14-reuse.md) and [language growth](milestones/M15-language.md) retain their original checkpoints, protected nominations, matched continuations and two-phase stopping rule. The revised milestones satisfy neither the activation condition nor either phase of that experiment. Keep the [frozen extension](protocol/revisit.json) disabled.

### 3. Is it worth scaling? · M16–M18

Only after review, compare on fresh families. Four-state scanners are a candidate population. Establish the semantics, usable family count and costs first. Introduce learned scoring and evolving challenges separately. Expand to long unattended runs only after a short run survives interruption, independent replay and cost review. A single independently useful theorem can justify investigation even if average performance is flat.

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
