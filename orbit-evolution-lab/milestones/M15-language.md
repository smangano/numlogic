# M15 · Measure what changes when the language grows

[Roadmap](../ROADMAP.md) · **Historical proposal on hold.** The current [M15 run-length design](M15-run-laws.md) is separate. The comparison below still requires the original [M14](M14-reuse.md) checkpoints and has not been activated.

**Demonstration.** Revisit a protected method after a new operation becomes available. Explain which capability first enabled the new result.

Activate only the change specified and hashed at [M12](M12-programs.md#feasibility-before-m13), after the M14 checkpoint meets its declared condition. The proposed change is a bounded loop that revisits the whole word until a program-defined condition holds or its declared pass limit is reached. M12 already allows a single pass over the bits. Charge each pass. Hold representation, population size and fitness fixed. Record whether the new construct is shorthand for an older program or changes what can be expressed.

| Continuation | Old language | Expanded language |
|---|---|---|
| Restart without helpers | Baseline | Effect of the new operation alone |
| Inherit the checkpoint library | Effect of earlier helpers alone | Opportunity for a new combination |

Keep task order, starting distributions for common operations, checker, partner trials and cost accounting comparable. Record library construction cost separately and in the total. If the verifier also must change, rerun the old language through the updated verifier before attributing gains.

## Acceptance

- [ ] Compare the specification, costs and tests with the pre-M13 hashes. A mismatch pauses the planned comparison. Record any replacement as a separate exploratory design.
- [ ] Existing helpers execute unchanged in both versions or carry an explicit migration and equivalence test. A broken migration blocks comparison.
- [ ] Report the four cells, paired changes, regressions and a minimal dependency trace. Separate a shorter expression, a newly reachable search result and a mathematical increase in expressiveness. Only a proof establishes the last.

**Decision.** After two budgeted phases with genuine opportunities to combine and no added checked family or reused checked intermediate result, pause this expansion. Preserve the snapshot. Determine whether the failure was in nomination, retrieval, representation, combination or verification. If a contribution survives replay, review it before [M16](M16-transfer.md). Further additions such as structured recursion or transformations of proof programs require separate comparisons.

**Optional Wolfram view.** Switch between the four continuations and show the first point where the constructions differ. Highlight missing trials and failed migrations.
