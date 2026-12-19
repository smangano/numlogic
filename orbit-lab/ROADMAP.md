# Orbit Lab roadmap

[Project guide](README.md) · [Reference cases](CONTROLS.md) · [Research rules](../AGENTS.md)

**Next assignment — M01.** The plan is in place. The driver has no implementation yet.

## Milestone tracker

Work in dependency order. Each row links to the brief for one implementation or decision. Replace the status with a link to the completion evidence when the checks pass.

| ID | Deliverable | Depends on | Status |
|---|---|---|---|
| [M01](milestones/M01-trace.md) | Trace one rule on exact integers | — | Ready |
| [M02](milestones/M02-outcomes.md) | Detect first descent, cycles and resource limits | M01 | Planned |
| [M03](milestones/M03-pairs.md) | Generate one-edit neighbors and find the first failing input | M02 | Planned |
| [M04](milestones/M04-replay.md) | Save, resume and replay an experiment | M03 | Planned |
| [M05](milestones/M05-baseline.md) | Reproduce the historical baseline end to end | M04 | Planned |
| [M06](milestones/M06-observers.md) | Compare orbit statistics and observation budgets | M05 | Planned |
| [M07](milestones/M07-explanations.md) | Export inspectable examples and check known explanations | M05 | Planned |
| [M08](milestones/M08-decision.md) | Decide whether a fresh research trial is justified | M06, M07 | Review required |
| [M09](milestones/M09-learning.md) | Compare three ways of choosing training examples | M08 go decision | Conditional |
| [M10](milestones/M10-evolution.md) | Evolve machines and scoring formulas in controlled stages | M09 replication and review | Conditional |

## Release goals

**First working demo · M01–M03.** Someone at a terminal can change one operator, reproduce the two traces from 504 and find the first width at which the bounded guarantee changes. No database or model training is needed.

**Reproducible driver · M04–M05.** Interrupt a run, finish it, and recover the same ordered pairs and decisions as an uninterrupted run. Reproduce the 20,000-pair reference sample. This is the first independently useful release.

**Analysis tools · M06–M07.** These two milestones can proceed in parallel against the saved run format. M06 limits what each observer may see. M07 exposes the rule and evidence to a mathematician. Keep their outputs separate so that explanations cannot leak into predictions.

**Research decision · M08.** Stop with a usable laboratory if the proposed question has no adequate data, the literature already answers it, or a cheaper method suffices. The learning and evolution milestones remain optional.

## How the pieces fit

| Component | Accepts | Produces |
|---|---|---|
| Rule editor | Grammar, original tree and edit choice | Ordered parent and child, edit location and lineage |
| Orbit engine | Rule, start, tick and bit limits | Exact states, event times and stop reason |
| Evaluator | Rule pair, seed domain and deadline | Pass, fail or unknown per rule, with witnesses |
| Run store | Versioned configuration and ordered records | Resumable SQLite run and portable export |
| Observer | Permitted seed histories and a query allowance | Summary values, ranking and cost |
| Explanation tools | Selected witnesses and rules | Replayable traces, cycle checks and references to proofs |
| Optional learner | Audited development examples | Frozen scorer evaluated on unseen families |

Build the reference implementation with Python integers and the standard library. Keep one deterministic execution path working throughout. Store the original rule even when a simpler equivalent is available. The evaluator owns the answers and the observer receives only permitted evidence.

## When to expand the infrastructure

- **Performance.** Profile the M05 replay first. If execution time limits an approved campaign, measure time per tick and per eligible pair. Use independent batches on `neo` when more CPUs are needed. Introduce a C++ backend only for a measured bottleneck. Compare complete outputs against Python on wide integers, cycle boundaries and interrupted runs before accepting a speedup.
- **Wolfram.** Start with portable traces from M04. A notebook can consume them without a second simulator. Check the same bit order and exact integers against the reference cases.
- **Lean.** Use the existing Lean areas for a reviewed mathematical claim with explicit hypotheses. A machine-readable trace is evidence for a finite calculation. An unbounded claim needs its own proof.

## Decisions to keep visible

Record changes to rule syntax, observation budgets, deadlines, sampling distributions and acceptance thresholds before using them. Keep earlier runs readable. For future research, retire any test family that influenced a revision and preserve it as a regression case. See the [refinement protocol](../notes/orbit-feedback-design.md#how-to-keep-refining-the-experiment).
