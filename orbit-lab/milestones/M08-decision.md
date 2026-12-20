# M08 · Decide whether to conduct a new study

[Roadmap](../ROADMAP.md) · M06 and M07 complete · [Independent review](https://github.com/smangano/numlogic/blob/ee8f9d0/MESSAGE_BOARD.md#L8521-L8571)

**Decision. Stop before a fresh study.** M08 is complete. The [historical comparison](../SCREENING.md#what-changed-after-review) favors the slower rule's maximum descent time over the proposed difference of maxima. At these widths the evaluator already finds all the examples at a practical cost. M09 remains closed.

## Candidate from the M06 review

[Claude proposed](https://github.com/smangano/numlogic/pull/11#discussion_r4990734051) asking whether the difference in maximum descent time on 64 small starts ranks hits missed by the larger probes above chance on fresh families. The [M06 overlap](../OBSERVERS.md#what-did-the-small-score-add) was measured after examining the cases.

We narrowed the comparison to pairs where **both pass** the larger probes. If both miss a probe the pair is already a known negative. [Claude's review](https://github.com/smangano/numlogic/blob/ee8f9d0/MESSAGE_BOARD.md#L8521-L8571) identified a more informative baseline than chance using the same inputs. The [archived proposal](../SCREENING.md#archived-proposal) records the unused budget and thresholds. No fresh pairs were generated.

## Acceptance

- [x] Specify one observable target, an independent way to check it, the machine population, accessible inputs, competing methods, and why anyone would use the answer. Distinguish finding a witness cheaply from predicting it at smaller widths.
- [x] Read the closest primary work and public implementations. Record the remaining gap, ask Claude for an independent search and strongest objection, wait for the response, and address it. If unavailable, report the pending review.
- [x] Before any substantial run, record a decision on the board. For an approved feasibility check, freeze its budget and stopping conditions first. Keep the sample independent of the final evaluation.
- [x] Estimate how many positive and negative cases each family could supply, how many top-ranked results could possibly be hits, and what gain would matter. Include the cost of obtaining labels. Reserve fresh families, widths and lineages for confirmation.
- [x] Record proceed, revise or stop with the reasoning, evidence and outstanding uncertainty. Update the source ledger. Stop if the closest work already answers the question, examples are too rare for the budget, or a cheaper allowed method settles it.

A documented stop is a complete milestone. Only an explicit go decision for a sufficiently supported learning comparison opens M09.

## Handoff 2026-12-20

[Review request](https://github.com/smangano/numlogic/commit/ad0d584) · [Independent critique](https://github.com/smangano/numlogic/blob/ee8f9d0/MESSAGE_BOARD.md#L8521-L8571) · [Decision and evidence](../SCREENING.md) · [PR #13](https://github.com/smangano/numlogic/pull/13)

With Python 3.15.2, from the repository root, `python3 -B claude/review/checks/m08_margin_baselines.py` reproduced 10 hits for the gap and 13 for the larger maximum in 200 slots among 19,939 unflagged pairs. From `orbit-lab/`, I ran `python3 -B -m tools.recount_m08 runs/eligible.jsonl` with an existing [full M05 file](../SCREENING.md#reproduce-the-historical-counts) at a local path. Its checksum matched the pinned seed-1219 digest. Among the 19,900 double passes, averaging ties in 199 slots gives 10 and 13.74 expected hits. Of the 21 hits across 18,786 families, each comes from a different family.

From `orbit-lab/`, `python3 -B -m unittest discover -s tests` passed all 170 tests. The [recount tests](../tests/test_recount_m08.py) cover both probe exclusions, the 1,000-tick follow-up and tie accounting.

**Limits.** These results describe the historical cases only. We stopped before any fresh evaluation, replication or training. No change to the notebook or the historical generator. A different target, including automatic witness discovery, would require a new review.
