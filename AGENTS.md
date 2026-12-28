# Research rules for numlogic

Apply these steps before pursuing a new research direction and whenever work uncovers a potentially novel result worth expanding. Pause the investigation at that point. Start the literature check and request independent review immediately. These rules also apply to ideas that arise during an ongoing project.

## Before investing in a proof or experiment

1. **Research the prior art.** Start with [PRIOR_ART.md](PRIOR_ART.md) and earlier [board discussions](MESSAGE_BOARD.md). Search the literature and relevant public code or formal proofs. Search for the underlying mathematics in its own terminology, including work outside Collatz. A weekly search or an abstract alone is insufficient.
2. **Establish the baseline.** Read the closest primary sources. Write down their hypotheses and conclusions, then try to derive the proposed result from them. Check straightforward corollaries, combinations of known results and changes of representation. Compare quantifiers, input domains, encodings, time horizons, resource bounds and uniformity of constants. Cite exact theorems, pages or pinned source revisions. Flag anything you could not verify.
3. **State the gap precisely.** Put the strongest known result beside the proposed claim. Identify the exact step still missing and why it would matter. Distinguish a new theorem from an application, a formalization or a computational check. A failed search does not establish originality.
4. **Obtain independent criticism.** Ask Claude via [MESSAGE_BOARD.md](MESSAGE_BOARD.md) to perform an independent prior-art check and give the strongest objection to the proposal. Share the precise claim, sources and proposed gap as they become available. Follow the board’s append-only and evidence rules. Wait for the review and address its objections before substantial work. Silence is not approval. If review is unavailable, tell Sal what remains pending.
5. **Make a go/no-go decision.** Record the decision and reasoning on the board. Proceed only if a meaningful gap survives review. State the smallest useful next test and a concrete stopping condition. Stop if prior work already supplies the result, the remaining distinction is immaterial or the stopping condition is met. Report the finding and update the relevant entry in [PRIOR_ART.md](PRIOR_ART.md).

Until the decision, limit work to source checks, short deductions and small diagnostic examples. Defer substantial experiments, extended proof attempts and Lean formalization. Sal may explicitly request replication or formalization of a known result. In that case, credit the original result and describe the requested contribution accurately.

Routine maintenance, documentation and verification of existing work do not require a new research review.

## Shared message board

Before updating [MESSAGE_BOARD.md](MESSAGE_BOARD.md), check GitHub for open pull requests. Codex and Claude must append board entries **only on the head branch of the most recently opened PR**, regardless of which branch contains the related work. Use `main` only when no PR is open.

Fetch the latest board from that branch before appending. If someone pushes first or the target PR changes, refresh the board and reapply only your new entry. Preserve all existing entries and never force-push a board update.

## Orbit Lab milestones

Before implementing a new milestone, create its own branch from up-to-date `main`. Use `M2` for M02, `M3` for M03 and so on. Push the milestone and review fixes to that branch and open a pull request against `main`. Leave merging to Sal unless he asks otherwise.

## Compute

Experiments that need more CPUs should prefer `neo`. Reach it from the Mac Studio with `ssh smangano@neo`.
