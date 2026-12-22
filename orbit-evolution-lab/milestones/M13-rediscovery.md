# M13 · Run the bounded rediscovery comparison

[Roadmap](../ROADMAP.md) · Requires [M11](M11-referee.md) and [M12](M12-programs.md) · Branch `M13`

**Demonstration.** Starting with no learned library, run a sequence of tasks, restart an interrupted search, and show the program and checked evidence behind each outcome.

## Deliverables

1. Wrap the calibrated M12 runner in the [paired trial](../REDISCOVERY.md#proposed-paired-trial). All methods use the same producers and referee. Give each local method its own clean process. Match the two evolutionary methods on every setting except inheritance. Version and freeze the fixed baseline’s schedule.
2. Use the published M12 selection policy. Maintain separate opportunities for complete solutions, distinct checked subgoals and behavioral diversity. Use a bounded supply of random parents. Record which criterion saved each member and separate partial credit from the externally judged outcome.
3. Instrument every proposal and checkpoint. Charge duplicate work. Archive the programs that generated each claim, failures, proof evidence, resource totals and actual steps taken. Use deterministic evaluation order on the reference host. Test restart against a fixed work count independently of timing variation.
4. Require the [M12 feasibility report](M12-programs.md#feasibility-before-m13) and verify both language hashes. Confirm costs and the identity of the runner and settings. Any change affecting outcomes or throughput requires fresh calibration before the trial. Freeze the trial manifest and run with only the initial language. Audit all accepted results in a clean process. Keep AI proposals, reference answers and any human assistance in separate reports. Reset the library before each schedule, even between paired variants.

## Acceptance

- [ ] Show the [M12 random-table rates](M12-programs.md#how-often-does-a-producer-succeed-on-a-random-table) beside the rediscovery results, outside the scored slots. Keep these separate from random programs on the pilot targets.
- [ ] Reconstruct [all 12 schedules](../REDISCOVERY.md#order-and-budget) from raw events. Verify four appearances per family in each primary position. Reconcile the 180 primary slots and 60 transfer slots separately, including misses and costs.
- [ ] Compare scores out of three, with an empty-library control on task one. Removing the fourth task must leave every primary score unchanged. Report fourth-task results by direction. Credit a particular helper only after [a controlled replay](../REDISCOVERY.md#verdicts-and-interpretation). The reset method never sees previous tasks.
- [ ] A forced interruption and resume give the same proposals, ancestry and checked results under a fixed work count. No work is credited twice. Parameter drift stops resume.
- [ ] Publish the full results and reasons to proceed, repair or pause. Public targets demonstrate rediscovery only.

**Handoff to [M14](M14-reuse.md).** Preserve checkpoints from before a helper was used. Identify a credible partner opportunity. If none exists, report why. A failed comparison never authorizes an automatic larger run.

**Optional Wolfram view.** Filter by method, family order, representative and seed. Inspect evidence, timing, obligations and failure witnesses. Show cross-family gains separately from the fourth task. Report missing data explicitly.
