# Orbit Evolution Lab roadmap

[Project guide](README.md) · [First experiment](REDISCOVERY.md) · [Wolfram integration](wolfram/README.md) · [Research decision](../notes/orbit-evolution-lab.md#after-claudes-independent-review)

**First deliverable.** Given a candidate argument for a known machine, show exactly which part the verifier accepts and where an altered argument breaks. Only then can we interpret a search that comes up empty.

## Milestones

Numbers continue after [Orbit Lab M10](../orbit-lab/PROOF-SELECTION.md) so each implementation has a distinct repository branch. Each brief defines its deliverable, Wolfram interaction, checks and handoff. No implementation milestone is complete.

| Milestone | Question answered at handoff | Depends on | Status |
|---|---|---|---|
| [M11 · Referee](milestones/M11-referee.md) | Can we check the real arguments and reject broken ones through the same interface? | Existing proofs | Next |
| [M12 · Candidate programs](milestones/M12-programs.md) | Can the language express the answers and generate alternatives without being told the answers? | M11 | Planned |
| [M13 · Rediscovery](milestones/M13-rediscovery.md) | Which approaches recover independently checked proofs at the same cost? | M11–M12 | Planned |
| [M14 · Delayed reuse](milestones/M14-reuse.md) | Can an unused helper become useful later, and can reviewers identify it in advance? | M13 diagnostic | Conditional |
| [M15 · Language growth](milestones/M15-language.md) | Did the library, the new operations or their combination unlock the result? | M14 checkpoints | Conditional |
| [M16 · Fresh families](milestones/M16-transfer.md) | Does the method transfer to previously unseen groups of machines? | M15 review | Conditional |
| [M17 · Evolving fitness](milestones/M17-feedback.md) | Can new training problems, learned features and evolved scoring programs improve verified yield? | M16 evaluation protocol | Conditional |
| [M18 · Long runs](milestones/M18-campaign.md) | Can larger populations accumulate useful methods reliably without continuous AI assistance? | Reviewed evidence and measured costs | Conditional |

## Three decisions

### 1. Can we observe discovery? · M11–M13

Run the [rediscovery diagnostic](REDISCOVERY.md) on 321, 25902, 17169 and 17262. Use archived proofs privately to check the referee, then let independent search procedures propose programs. Compare verified outcomes and remaining obligations. A correct unfamiliar proof is a success. A missing verifier is an engineering issue. A valid finding that another method already supplies is a rediscovery.

**Handoff.** Publish the complete comparison including misses and costs. If the measurement fails, repair it before interpreting results. If the measurements work, look for a reusable contribution worth replaying. A successful rediscovery alone says little about what transfers.

### 2. Can discoveries accumulate? · M14–M15

Save checkpoints and identify promising partial discoveries before showing the next tasks. Compare independent AI nominations with immediate rewards, random recall and unrestricted search without extra recall. Allow one predeclared change in language even if there is no earlier win. Run the old and expanded languages with and without inherited helpers.

**Handoff.** Require evidence of a contribution in a fresh continuation. After two budgeted phases with genuine opportunities to combine and no added checked family or reused checked intermediate result, pause this expansion. Preserve the archive. Determine whether the failure was in nomination, retrieval, representation, combination or verification. A better random or directed method becomes a baseline the lab can use.

### 3. Is it worth scaling? · M16–M18

Only after review, compare on fresh families. Four-state scanners are a candidate population. Establish the semantics, usable family count and costs first. Introduce learned scoring and evolving challenges separately. Expand to long unattended runs only after a short run survives interruption, independent replay and cost review. A single independently useful theorem can justify investigation even if average performance is flat.

**Handoff.** Report results by difficulty and family, the new mathematical capabilities, regressions, and the best simpler alternative. Each change that uses evaluation feedback requires fresh groups for the next confirmation. There is no automatic progression to a larger run.

## What persists across phases

| Record | Contents | Rule |
|---|---|---|
| Problem | Exact transition rules, input domain, goal, representation, family and split | The evaluator alone sees hidden labels and relatedness metadata. |
| Program | Typed expression, parents, dependencies, language version and cost | Preserve both the original expression and any simplified form. |
| Claim | Assumptions, quantified conclusion, obligations and supporting evidence | A candidate can submit an unfamiliar claim for later review. |
| Library | Reusable executable helpers and checked lemmas with explicit domains | Keep compatible versions callable. Log every attempted use. |
| Protected collection | Reviewer, reasons, predicted partner, date and snapshot | Retain the program and dependencies even when inactive. Sal controls release from protection. |
| Failure archive | Counterexamples, unsupported forms, resource limits and errors | A single failed proposal never rules out an entire method. |
| Experiment | Frozen manifests, costs, checkpoints, random states, checker versions, audit and outputs | Make a result independently replayable without the live search process. |

**Who does what.** A local driver owns computation and recording. Mathematica is the main workbench for examining cases, comparing outcomes, inspecting proof dependencies and preparing nominations. An independent checker decides which claims are certified. Reviewers may suggest new mathematics, recorded separately from unassisted discoveries. The default loop requires no paid AI calls.

## Delivery convention

1. Start each implementation from updated `main` on its own branch, `M11`, `M12` and so on. Keep this project under `orbit-evolution-lab/`. Share existing mathematical modules under [lean/](../lean/README.md). Keep the old driver and its saved runs readable.
2. Supply a local command, a small offline example, tests including negative cases, and the corresponding notebook view. Verify notebook data against the command-line record. Keep the heavy work out of the front end. Prefer `neo` when additional CPUs are justified.
3. In the milestone brief record actual commands, commit, environment, measured cost, acceptance evidence, failures and decision. Link the evidence in the tracker. Push the branch and open a PR against `main` for review. Sal merges.
4. Apply the [research rules](../AGENTS.md) at each new direction or potentially novel finding. Check the relevant prior art, request independent criticism on the board and resolve objections before substantive work. Tracking a future option here does not approve it.
