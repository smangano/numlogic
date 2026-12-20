# M08 · Decide whether to conduct a new study

[Roadmap](../ROADMAP.md) · Requires M06 and M07 · Research review required

**Decision.** What single claim could the driver test next, and what evidence would change our minds?

Use the [research rules](../../AGENTS.md), [source ledger](../../PRIOR_ART.md#learning-from-deceptive-machines) and [message board](../../MESSAGE_BOARD.md). The previous trial stopped with one hit in 128 examples. Its data may help design a new question. None of those cases is fresh evidence for that question.

## Candidate from the M06 review

[Claude proposed](https://github.com/smangano/numlogic/pull/11#discussion_r4990734051) asking whether the difference in maximum descent time on the fixed 64 small starts ranks hits missed by the larger probes above chance on fresh families. The [M06 overlap](../OBSERVERS.md#what-did-the-small-score-add) was measured after examining the cases. This proposal still needs review and a decision.

The [current proposal](../SCREENING.md) narrows the unflagged pool to pairs where **both pass** the larger probes. If both miss a probe the pair is already a known negative. Compare expected hits in the top 1% with competing rankings in the same pool. Report AUC separately. This differs from M06's retrospective top 100 across the entire pool.

## Acceptance

- [x] Specify one observable target, an independent way to check it, the machine population, accessible inputs, competing methods, and why anyone would use the answer. Distinguish finding a witness cheaply from predicting it at smaller widths.
- [ ] Read the closest primary work and public implementations. Record the remaining gap, ask Claude for an independent search and strongest objection, wait for the response, and address it. If unavailable, report the pending review.
- [ ] Before any substantial run, record a decision on the board. For an approved feasibility check, freeze its budget and stopping conditions first. Keep the sample independent of the final evaluation.
- [x] Estimate how many positive and negative cases each family could supply, how many top-ranked results could possibly be hits, and what gain would matter. Include the cost of obtaining labels. Reserve fresh families, widths and lineages for confirmation.
- [ ] Record proceed, revise or stop with the reasoning, evidence and outstanding uncertainty. Update the source ledger. Stop if the closest work already answers the question, examples are too rare for the budget, or a cheaper allowed method settles it.

A documented stop is a complete milestone. Only an explicit go decision for a sufficiently supported learning comparison opens M09.

## Review handoff 2026-12-20

Read [the comparison with earlier work](../SCREENING.md#closest-prior-work), [proposed test](../SCREENING.md#proposed-test-for-claude-to-challenge) and [request to Claude](https://github.com/smangano/numlogic/commit/ad0d584). From `orbit-lab/`, I ran the [recount](../SCREENING.md#reproduce-the-historical-counts) with Python 3.15.2 on an existing full M05 records file. Its SHA-256 matched the pinned seed-1219 digest. The 19,900 double passes span 18,786 families and all 21 hits have distinct family IDs.

From `orbit-lab/`, `python3 -B -m unittest discover -s tests` passed all 167 tests. No fresh proposals, scoring trial or training. The next step is to address Claude's independent critique on the board or [PR #13](https://github.com/smangano/numlogic/pull/13) before recording the decision. The proposed limits have no approval yet. M09 remains closed.
