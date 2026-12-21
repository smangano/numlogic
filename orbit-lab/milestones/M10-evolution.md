# M10 · Evolve machines and scoring formulas

**Archived proposal.** Its M09 prerequisite was never met. See the [current M10 design](M10-proof-selection.md) and [roadmap](../ROADMAP.md).

**Question.** Which part of the feedback loop helps us discover useful cases at a fixed total cost?

Run the stages separately. Each stage needs a frozen comparison, a failure criterion and untouched evaluation families. Stop before the next stage if its prerequisite fails.

1. **Evolve the examples.** Freeze the panel for each round. Mutate the common portion of neighboring rules, preserve their one edit and check eligibility again. Compare with random mutations under the same edit mix and cost. Retain both false alarms and missed positives.
2. **Evolve the formulas.** Freeze the generator. Compare short expressions over the permitted orbit statistics with the trained ensemble. Charge expression size and observation cost. For a winning formula, show which terms matter by removing them one at a time.
3. **Test joint feedback.** Only when the separate comparisons justify it, alternate the populations. Compare with the best fixed strategy. Keep previous failure cases for regression and reserve unseen families for confirmation.

The [original reward proposal](../../notes/orbit-feedback-design.md#how-the-evolutionary-loop-would-work-if-the-pilot-succeeds) uses the smallest absolute error among predictors after labeling. Check that reward on toy panels before adopting it. Never let a scorer supply its own truth labels.

## Acceptance

- [ ] Replay a generation exactly, including parents, rejected mutations, archive changes, costs and model versions.
- [ ] Check total discovery yield, variety of mechanisms and performance on fresh families. Report duplicated lineages and trivially disguised triggers separately.
- [ ] Preserve the smallest explanatory examples, failures and reproducible reports. Pause on potentially novel findings for the repository’s prior-art and review process before expanding them.

A positive discovery rate and a general mathematical explanation are separate results. Report each at the level actually established.
