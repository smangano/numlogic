# M03 · Generate and compare neighboring rules

[Roadmap](../ROADMAP.md) · Requires [M02](M02-outcomes.md)

**User story.** Show me a one-operator edit and the smallest starting value that changes the answer to a finite descent question.

Define a versioned generator configuration with the primitive set, grammar depth, literal and shift ranges, selection weights, allowed edits and random seed. Keep random streams for edits and observation samples separate. Record the original parent, edit path, old and new subtrees, child, and family identity before any simplification. Count original operation and literal costs. Keep unordered pair identity separate from edit direction.

Build a comparison command for supplied pairs as well as generated ones. Evaluate each rule on all starts from 2 up to the exclusive cutoff. A concrete failure settles that rule’s universal test. A pass requires complete coverage. Preserve unknowns and distinguish the earliest observed failure from a verified minimum if any earlier start is unresolved.

## Acceptance

- [ ] Replay an edit and recover the exact child. Reversing a pair preserves its unordered identity. Changing observation seeds leaves generation unchanged.
- [ ] Both rules in pair 3729 pass at eight bits, exactly one fails at nine bits, and 504 is the minimum failing seed. Its bit length is nine. Show the differing operator.
- [ ] Report both-fail, both-pass, one-pass and inconclusive cases. A single unresolved rule never produces a confirmed hit.
- [ ] For pair 16813 the seed 561 descends at 33 while the 64-step all-seed test through 4,095 still fails. Save the other witness.
- [ ] The two [three-shift controls](../../notes/orbit-feedback-design.md#a-control-that-defeats-every-small-orbit-classifier) agree on every history below 8 and receive opposite larger-cutoff labels.
- [ ] Compare both 3729 traces in the notebook with a shared tick and bit window. Mark missing states explicitly when the traces have unequal lengths.

**Stop here.** Deliver the local demo and fixtures. Leave broad population searches and ranking to later milestones.
