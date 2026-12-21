# M15 · Measure what changes when the language grows

[Roadmap](../ROADMAP.md) · Requires [M14](M14-reuse.md) checkpoints · Branch `M15`

**Demonstration.** Revisit a protected method after a new operation becomes available. Explain which capability first enabled the new result.

Choose one change in advance. A candidate is a bounded loop that revisits the whole word until a program-defined condition holds. M12 already allows a pass over its bits. Do not introduce a new representation, larger population and new fitness rule at the same time. Record the expressiveness and resource limits of both languages. A convenient abbreviation can still be useful even when expansion into older primitives is possible.

| Continuation | Old language | Expanded language |
|---|---|---|
| Restart without helpers | Baseline | Effect of the new operation alone |
| Inherit the checkpoint library | Effect of earlier helpers alone | Opportunity for a new combination |

Keep task order, starting distributions for common operations, checker, partner trials and cost accounting comparable. Record library construction cost separately and in the total. If the verifier also must change, rerun the old language through the updated verifier before attributing gains.

## Acceptance

- [ ] Existing helpers execute unchanged in both versions or carry an explicit migration and equivalence test. A broken migration blocks comparison.
- [ ] Report the four cells, paired changes, regressions and a minimal dependency trace. Separate a shorter expression, a newly reachable search result and a mathematical increase in expressiveness. Only a proof establishes the last.
- [ ] **Wolfram.** Switch between the four continuations and show the first point where the constructions differ. Highlight missing trials and failed migrations.

**Decision.** Apply the [two-phase stopping rule](../ROADMAP.md#2-can-discoveries-accumulate--m14m15) to the M14 and M15 opportunities. If a contribution survives replay, review it before [M16](M16-transfer.md). Preserve the snapshot if expansion pauses. Further additions such as structured recursion or transformations of proof programs require separate comparisons.
