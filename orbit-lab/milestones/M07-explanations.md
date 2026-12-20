# M07 · Explain individual witnesses

[Roadmap](../ROADMAP.md) · Requires [M05](M05-baseline.md) · Can run alongside M06

**User story.** From a surprising row in a report, open the exact rule, its edit, the relevant binary states and the evidence for each conclusion.

Produce a compact Markdown case report and a portable machine-readable record. Include seed, rule versions, original edit, observation limits, tick numbers, integer and binary states, and a replay command. Show the transition from the last distinct state back to a prior one for cycle claims. Keep source-aware explanations out of the blind observer interface.

Use the [development controls](../CONTROLS.md). A written argument gets a source and explicit hypotheses. A machine-checked proof needs a replayable checker or formal statement with its assumptions. Recognizing a pattern in a trace produces a candidate explanation only.

For 3729 A, reuse the [M05 doubling check](../HISTORICAL.md#check-the-doubling-argument-for-3729) suggested in [PR 10](https://github.com/smangano/numlogic/pull/10#discussion_r4990137223). Show the checked tree, seed, disjoint blocks and induction step. Distinguish its evidence from 3533’s written argument and from the observed bit limits in both cases.

## Acceptance

- [ ] Reconstruct and check the period-eight witness for pair 15043. Reject a changed transition and an incorrect period.
- [ ] For 5638 show both the original deadline miss and later descent. For 16813 separate the first seed’s fate from the rule-level result.
- [ ] Show 3729 and 3533 with their linked growing-block arguments. Removing a proof reference leaves the observed trajectory intact and removes the supporting proof claim. A large value alone never becomes a proof.
- [ ] Open the evidence for a selected witness in the Wolfram Notebook. Show the original edit, cycle or proof reference and a reproducible static chart. Check ticks, bit order and exact integers against Python.

**Stop here.** Automatic synthesis of new invariants, Lean formalization and interactive notebooks are follow-ups with their own scope.
