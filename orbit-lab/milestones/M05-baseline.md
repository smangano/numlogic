# M05 · Reproduce the historical experiment

[Roadmap](../ROADMAP.md) · Requires [M04](M04-replay.md) · [Expected counts](../CONTROLS.md#historical-replay)

**User story.** Before I trust a new generator, show that the driver can reproduce the old results and tell me where a mismatch first appears.

Implement a named historical configuration using the [pinned generator](https://github.com/smangano/numlogic/blob/839ca97/claude/review/checks/feedback_target_baselines.py). Preserve the proposal order, random draws, rejection logic, unordered duplicate handling and one-based indices. If historical sampling shares a random stream, isolate that behavior in the compatibility configuration. Keep the earlier scripts unchanged as comparison tools.

**Profiling baseline from [PR #5](https://github.com/smangano/numlogic/pull/5#discussion_r4989329963).** On 5638 A, seeds 2 through 4,095 and deadline 32, Claude measured 58 ms for M02 versus 5 ms for the historical `dtime` check. A local repeat on macOS ARM64 with Python 3.15.2 took 43.6 ms versus 3.8 ms (median of five sweeps, using the original arithmetic directly for `dtime`). All 4,094 answers agreed, with 364 misses and zero unknowns. Time the full replay by phase before extrapolating. The comparison includes tree interpretation, repeat detection and prefix retention. Profile their costs separately before optimizing.

## Acceptance

- [ ] Provide a quick check for 781 proposals, 128 eligible pairs and one hit. Report that this fails the original feasibility threshold of eight.
- [ ] Provide a separate full replay command. Match every row in the [reference table](../CONTROLS.md#historical-replay), including the two false positives. Compare pair identities and the earliest failing seeds against the audit, not just totals.
- [ ] Check the longer history for the nine filtered cases using [Claude’s follow-up](../../claude/review/checks/feedback_survivors.py). Distinguish two delayed descents, five cycle cases and two cases with separate growth arguments. A bit cap alone remains inconclusive about escape.
- [ ] Publish a small run manifest, summary and measured time by phase. Make the first discrepancy replayable with both versions and the original inputs.
- [ ] Document separate routine and full replay commands and check them from a clean checkout.
- [ ] Filter the portable run summary in the notebook, select pair 3729 and recover its 504 witness without regenerating the population.

**Release decision.** This is the first reusable driver. A faithful reproduction of the failed feasibility screen is a passing software test. Retain the old corpus for development only. Do not train a model or change the historical cutoff to improve its yield.
