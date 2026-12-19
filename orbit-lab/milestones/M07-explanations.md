# M07 · Explain individual witnesses

[Roadmap](../ROADMAP.md) · Requires [M05](M05-baseline.md) · Can run alongside M06

**User story.** From a surprising row in a report, open the exact rule, its edit, the relevant binary states and the evidence for each conclusion.

Produce a compact Markdown case report and a portable machine-readable record. Include seed, rule versions, original edit, observation limits, tick numbers, integer and binary states, and a replay command. Show the transition from the last distinct state back to a prior one for cycle claims. Keep source-aware explanations out of the blind observer interface.

Use the [development controls](../CONTROLS.md). A written argument gets a source and explicit hypotheses. A machine-checked proof needs a replayable checker or formal statement with its assumptions. Recognizing a pattern in a trace produces a candidate explanation only.

## Acceptance

- [ ] Reconstruct and check the period-eight witness for pair 15043. Reject a changed transition and an incorrect period.
- [ ] For 5638 show both the original deadline miss and later descent. For 16813 separate the first seed’s fate from the rule-level result.
- [ ] Show 3729 and 3533 with their linked growing-block arguments. Removing a proof reference leaves the observed trajectory intact and removes the supporting proof claim. A large value alone never becomes a proof.
- [ ] Export a small table readable from Wolfram Language or another independent reader. Check ticks, bit order and integer values against Python, including a value outside the 64-bit range.

**Stop here.** Automatic synthesis of new invariants, Lean formalization and interactive notebooks are follow-ups with their own scope.
