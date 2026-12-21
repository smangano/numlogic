# Orbit Lab roadmap

[Project guide](README.md) · [Reference cases](CONTROLS.md) · [Research rules](../AGENTS.md)

**M01 through M08 complete.** [M08 ended with a documented stop](SCREENING.md#what-changed-after-review). [Compare the observers](OBSERVERS.md) or [inspect a witness](WITNESSES.md). No fresh training or evolution study is approved.

**Redesign stopped before M09a.** The [six examples from review](DISCOVERY.md#review-of-the-six-examples) illustrate why counting progression identities cannot measure the all-input proof boundary. The usefulness of evolving fitness formulas remains open.

**Next decision · [M10 proof selection](milestones/M10-proof-selection.md).** Can the generator, a Boolean circuit or short orbits help choose a proof search? First establish how often the searches succeed on different families. The [M9 width audit](PROOF-BOUNDARY.md#what-independent-review-changed) found a cheaper direct test. Keep it as the first check. The new design awaits independent review.

## Milestone tracker

Work in dependency order. Each row links to the brief for one implementation or decision. Replace the status with a link to the completion evidence when the checks pass.

| ID | Deliverable | Depends on | Status |
|---|---|---|---|
| [M01](milestones/M01-trace.md) | Trace one rule on exact integers | — | [Complete](milestones/M01-trace.md#handoff-2026-12-19) |
| [M02](milestones/M02-outcomes.md) | Detect first descent, cycles and resource limits | M01 | [Complete](milestones/M02-outcomes.md#handoff-2026-12-19) |
| [M03](milestones/M03-pairs.md) | Generate one-edit neighbors and find the first failing input | M02 | [Complete](milestones/M03-pairs.md#handoff-2026-12-19) |
| [M04](milestones/M04-replay.md) | Save, resume and replay an experiment | M03 | [Complete](milestones/M04-replay.md#handoff-2026-12-19) |
| [M05](milestones/M05-baseline.md) | Reproduce the historical baseline end to end | M04 | [Complete](milestones/M05-baseline.md#handoff-2026-12-19) |
| [M06](milestones/M06-observers.md) | Compare orbit statistics and observation budgets | M05 | [Complete](milestones/M06-observers.md#handoff-2026-12-20) |
| [M07](milestones/M07-explanations.md) | Export inspectable examples and check known explanations | M05 | [Complete](milestones/M07-explanations.md#handoff-2026-12-20) |
| [M08](milestones/M08-decision.md) | Decide whether a fresh research trial is justified | M06, M07 | [Complete · stop](milestones/M08-decision.md#handoff-2026-12-20) |
| [M09](milestones/M09-learning.md) | Compare three ways of choosing training examples | M08 go decision | Closed by M08 |
| [M10](milestones/M10-proof-selection.md) | Predict which proof search will succeed from G, B and O | Review, then a test of proof overlap and cost | Design only |

The [earlier evolution brief](milestones/M10-evolution.md) is archived. M10 uses a different prediction target and leaves the M08 and M09 stops in force.

## Release goals

**First working demo · M01–M03.** Someone at a terminal can change one operator, reproduce the two traces from 504 and find the first width at which the bounded guarantee changes. No database or model training is needed.

**Reproducible driver · M04–M05.** [M04](RUNS.md) checks that interrupting and resuming an indexed SQLite run preserves the ordered pairs and decisions. [M05](HISTORICAL.md#verify-the-general-evaluator) starts from seed 1219 each time. The 52-second historical replay checks the specialized screen on 20,000 eligible pairs and the general evaluator on 82 saved pairs. Use `historical --full --check-all` to verify the general evaluator on all 20,000. Neither historical command exercises SQLite recovery.

**Analysis tools · M06–M07.** [M06](OBSERVERS.md) limits what each observer may see. [M07](WITNESSES.md) exposes the rule and evidence to a mathematician. Keep their outputs separate so that explanations cannot leak into predictions.

**Research decision · M08.** Stop with a usable laboratory if the proposed question has no adequate data, the literature already answers it, or a cheaper method suffices. The learning and evolution milestones remain optional.

## Wolfram Notebook integration

Use the notebook as the primary place to explore results. Keep each computation runnable without a front end. The [trace format and tests](wolfram/README.md) are the shared contract.

| Stage | Interaction in the notebook | Acceptance evidence |
|---|---|---|
| Available now | Explore six reference rules, change seeds, scrub through time, inspect low or high bits, import and export exact traces | [Notebook](wolfram/OrbitLab.nb) and [Wolfram checks](wolfram/test.wls) |
| M01 complete | [Run a Python rule](wolfram/README.md#run-a-python-rule) and view it in the same panel | All 97 states of the 504 example matched, including values over 64 bits |
| M02 complete | [Jump to a deadline, descent, repeat, cycle entry or cutoff](wolfram/README.md#analyze-a-run) | Rule 5638 preserves the miss at tick 64 and shows the descent at tick 86 |
| M03 complete | [Compare neighboring rules](wolfram/README.md#compare-neighboring-rules) on a shared timeline and bit window | [3729 at seed 504](wolfram/comparison-preview.png) shows B reaching zero at tick 1 and marks later states as missing |
| M04 complete | [Open a saved pair](wolfram/README.md#open-a-saved-pair) with its manifest and two focused histories | [Offline playback](wolfram/export-preview.png) preserves the deadline, events and 105-bit final state |
| M05 complete | [Filter a historical run and select a pair](wolfram/README.md#browse-the-historical-replay) | [Pair 3729 at 504](wolfram/history-preview.png) loads from the 82 saved comparisons without regenerating the population |
| M06 complete | [Select a point and open a permitted trace](wolfram/README.md#explore-observer-measurements) | [Small orbit from 220](wolfram/observer-preview.png) with separate access to post-evaluation outcomes |
| M07 complete | [Inspect the original edit, event and supporting argument](wolfram/README.md#inspect-a-witness) | [Pair 15043 at tick 8](wolfram/witness-preview.png) shows the exact step that closes the cycle |
| M10 proposed | Compare growth, circuits and traces, then reveal proof attempts | Offline replay of the overlap table and, if training proceeds, predictions and proof costs |

## How the pieces fit

| Component | Accepts | Produces |
|---|---|---|
| Rule editor | Grammar, original tree and edit choice | Ordered parent and child, edit location and lineage |
| Orbit engine | Rule, start, tick and bit limits | Exact states, event times and stop reason |
| Evaluator | Rule pair, seed domain and deadline | Pass, fail or unknown per rule, with witnesses |
| Wolfram interface | Local examples and versioned traces | Interactive charts, binary states and exact tables |
| Run store | Versioned configuration and ordered records | Resumable SQLite run and portable export |
| Observer | Permitted seed histories and a query allowance | Summary values, ranking and cost |
| Explanation tools | Selected witnesses and rules | Replayable traces, cycle checks and references to proofs |
| Optional learner | Audited development examples | Frozen scorer evaluated on unseen families |

Build the reference implementation with Python integers and the standard library. Keep one deterministic execution path working throughout. Store the original rule even when a simpler equivalent is available. The evaluator owns the answers and the observer receives only permitted evidence.

## When to expand the infrastructure

- **Performance.** Profile the M05 replay first. If execution time limits an approved campaign, measure time per tick and per eligible pair. Use independent batches on `neo` when more CPUs are needed. Introduce a C++ backend only for a measured bottleneck. Compare complete outputs against Python on wide integers, cycle boundaries and interrupted runs before accepting a speedup.
- **Lean.** Use the existing Lean areas for a reviewed mathematical claim with explicit hypotheses. A machine-readable trace is evidence for a finite calculation. An unbounded claim needs its own proof.

## Decisions to keep visible

Record changes to rule syntax, observation budgets, deadlines, sampling distributions and acceptance thresholds before using them. Keep earlier runs readable. For future research, retire any test family that influenced a revision and preserve it as a regression case. See the [refinement protocol](../notes/orbit-feedback-design.md#how-to-keep-refining-the-experiment).
