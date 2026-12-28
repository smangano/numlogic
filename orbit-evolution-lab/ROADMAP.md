# Orbit Evolution Lab roadmap

[Project guide](README.md) · [First experiment](REDISCOVERY.md) · [Wolfram integration](wolfram/README.md) · [Research decision](../notes/orbit-evolution-lab.md#after-claudes-independent-review)

**Current objective.** [M15 · Rediscover the proof of 13814](milestones/M15-13814.md). Can we evolve a procedure that turns an unfinished argument into a checked step another program uses? Give programs a fourth input **P**, the history of proof attempts, alongside the generator **G**, Boolean machine **B** and observations **O**. [Design under review](https://github.com/smangano/numlogic/commit/1e992e7). No experiments authorized by this roadmap.

**Why these stages?** [Syntax-guided synthesis and Syndicate](../PRIOR_ART.md#orbit-evolution-lab) give precedents for proposing expressions, checking them and using counterexamples or invariants to improve them. The [M11 calibration](milestones/M11-referee.md#calibration-results) establishes proof generation for four supplied measurements. The later question is whether preserving a helper that has yet to solve anything changes what the search can prove after a new operation is available.

## Milestones

Numbers continue after [Orbit Lab M10](../orbit-lab/PROOF-SELECTION.md) so each implementation has a distinct repository branch. Each brief defines its deliverable, checks and handoff. The Wolfram views are planned alongside them. A missing view never blocks a mathematical verdict or the next experiment. M11 passed its controls. M12 verified every reference but hit a ceiling on its development tasks. The M13 discovery pass ended with zero proofs. The first scored cross-task comparison is on hold.

| Milestone | Question answered at handoff | Depends on | Status |
|---|---|---|---|
| [M11 · Proof generation and checking](milestones/M11-referee.md) | Can shared procedures generate and independently verify evidence for unseen submissions? | Existing proofs | [Implemented](milestones/M11-referee.md#calibration-results) |
| [M12 · Candidate programs](milestones/M12-programs.md) | Can proposals reach the checker in budget, and can our controls distinguish methods? | M11 | [Ceiling reached](milestones/M12-programs.md#results-on-the-studio) |
| [M13 · Rediscovery](milestones/M13-rediscovery.md) | Does inheritance help on intermediate tasks? Can any method prove an unresolved case? | M11–M12 | [Discovery complete](DISCOVERY.md) · comparison paused |
| [M14 · Recover four known proofs](milestones/M14-regeneration.md) | Can the same search recover all four proofs from scanner rows alone? | M13 diagnostic | [Four verified](milestones/M14-regeneration.md#what-happened) |
| [M15 · Rediscover 13814](milestones/M15-13814.md) | Can one program build on another’s checked discovery? | M14, [known proof](../notes/13814-termination.md) | [Design only](protocol/proof-history.draft.json) · Independent review pending |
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

#### M15 · From partial progress to a second argument

The [run-length screens](milestones/M15-translation-screen.md#what-the-second-screen-changed) found local changes, but the cycle through 298 refuted the proposed transfer from 13820. A [later proof](../notes/13814-discovery.md) settled 13814. One argument ruled out endlessly adding one kind of permanent block. The blocks it could not handle suggested a position whose movement became the subject of a second proof. This gives us a known example of two discoveries working together.

The [trial](milestones/M15-13814.md#experiment-and-stopping-rules) asks whether a procedure assembled from elementary operations produces a verified contribution **beyond the first counter** that a second program uses. The mathematical goal is to exclude infinitely many block removals, allowing any finite wait between successive removals. All methods can query their own history. Compare evolution with fresh random programs, directed construction and an informed deterministic strategy. A direct success leaves the evolutionary test intact.

| Outcome | What it tells us |
|---|---|
| Recover the counter split or reference position | Calibration on a known problem |
| A new lemma supports verified progress on the remaining cases | Composition, subject to replay and a test with that lemma removed |
| Exclude infinite removals, then connect to scanner entry and persistence | Reconstruction of a known argument or a verified alternative |
| A frozen procedure generates a changed, correct step on 40338 | Adaptation within the same family, subject to separate review |

Keep the [known landmarks](milestones/M15-13814.md#reference-route-for-the-evaluator) private during search. Preserve verified steps, unused helpers and false starts in the [Wolfram design](wolfram/README.md#m15-proof-history-inspector). Record costs and misses even when a simpler approach wins.

The [original M15 plan](milestones/M15-run-laws.md) adapting the [Ligockis’ proof system](https://github.com/sligocki/busy-beaver/blob/8c498b4604c471f5a43a1318e96cb024aa5ffe3d/Code/Macro/Proof_System.py#L1079-L1146) stays available with its [draft limits](protocol/run-laws.draft.json). Its run-length experiment and merger search remain on hold. The redesigned M15 is a retrospective study. The [40338 adaptation](../notes/40338-termination.md) belongs to the same family and cannot count as fresh transfer.

**Earlier comparison on hold.** [Delayed reuse](milestones/M14-reuse.md) and [language growth](milestones/M15-language.md) retain their original checkpoints, protected nominations, matched continuations and two-phase stopping rule. The revised milestones satisfy neither the activation condition nor either phase of that experiment. Keep the [frozen extension](protocol/revisit.json) disabled.

### 3. Is it worth scaling? · M16–M18

**M16** tests whether a way of finding or combining proof steps transfers. A law tied to six specific rows needs fresh evidence on a different machine. **M17** can evolve how programs select unresolved cases, measurements and combinations to try next. Reward additional checked coverage and contributions to later proofs, with a separate record of cost and failed attempts. **M18** scales only after interruption, independent replay and cost checks. A single independently useful theorem can justify investigation even if average performance is flat.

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
| [Proof attempts P](milestones/M15-13814.md#what-an-attempt-contains) | Typed claims, hypotheses, proof dependencies, covered and unresolved cases, verdicts and costs | Later programs may query earlier records. Only checked premises in scope may support a proof. |
| Failure archive | Counterexamples, unsupported forms, resource limits and errors | A single failed proposal never rules out an entire method. |
| Experiment | Frozen manifests, costs, checkpoints, random states, checker versions, audit and outputs | Make a result independently replayable without the live search process. |

**Who does what.** The local driver records the search proposal, the evidence generated from it and the independent verdict separately. Mathematica is the main workbench for examining cases, comparing outcomes, inspecting proof dependencies and preparing nominations. Reviewers may suggest new mathematics, recorded separately from unassisted discoveries. The default loop requires no paid AI calls.

## Delivery convention

1. Start each implementation from updated `main` on its own branch, `M11`, `M12` and so on. Keep this project under `orbit-evolution-lab/`. Share existing mathematical modules under [lean/](../lean/README.md). Keep the old driver and its saved runs readable.
2. Supply a local command, a small offline example and tests including negative cases. Develop the corresponding notebook view from saved records. Verify it against the command-line record before relying on it. Publish any outstanding visualization work separately. Keep computation out of the front end and prefer `neo` when additional CPUs are justified.
3. In the milestone brief record actual commands, commit, environment, measured cost, acceptance evidence, failures and decision. Link the evidence in the tracker. Push the branch and open a PR against `main` for review. Sal merges.
4. Apply the [research rules](../AGENTS.md) at each new direction or potentially novel finding. Check the relevant prior art, request independent criticism on the board and resolve objections before substantive work. Tracking a future option here does not approve it.
