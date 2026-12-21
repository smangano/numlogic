# M13 · Run the bounded rediscovery comparison

[Roadmap](../ROADMAP.md) · Requires [M11](M11-referee.md) and [M12](M12-programs.md) · Branch `M13`

**Demonstration.** Starting with no learned library, run a sequence of tasks, restart an interrupted search, and show the program and checked evidence behind each outcome.

## Deliverables

1. Implement the [paired trial](../REDISCOVERY.md#proposed-paired-trial). All methods use the same referee. Give each local method its own clean process. Match the two evolutionary methods on every setting except inheritance. Version and freeze the fixed baseline’s schedule.
2. Keep the initial selection policy simple and public. Maintain separate opportunities for complete solutions, distinct checked subgoals and behavioral diversity. Use a bounded supply of random parents. Record which criterion saved each member and separate partial credit from the externally judged outcome.
3. Instrument every proposal and checkpoint. Charge duplicate work. Archive the programs that generated each claim, failures, proof evidence, resource totals and actual steps taken. Use deterministic evaluation order on the reference host. Test restart against a fixed work count independently of timing variation.
4. Freeze the manifest after timing controls. Run the local comparison and audit all accepted results in a clean process. Keep AI proposals, reference answers and any human assistance in separate reports. Do not reuse a winning library across seeds or orders.

## Acceptance

- [ ] Every planned slot has a record, including misses and failures. Recompute paired counts and costs from raw events. The first task has no inherited helpers. The reset method never sees previous tasks.
- [ ] A forced interruption and resume give the same proposals, ancestry and checked results under a fixed work count. No work is credited twice. Parameter drift stops resume.
- [ ] **Wolfram.** Filter by method, order and seed. Select any cell to inspect its evidence, timing, obligations and failure witness. Show gains and losses for inheritance separately. Report missing data explicitly.
- [ ] Publish the full results and reasons to proceed, repair or pause. Public targets demonstrate rediscovery only.

**Handoff to [M14](M14-reuse.md).** Preserve checkpoints from before a helper was used. Identify a credible partner opportunity. If none exists, report why. A failed comparison never authorizes an automatic larger run.
