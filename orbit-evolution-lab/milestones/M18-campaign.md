# M18 · Run and review a sustained campaign

[Roadmap](../ROADMAP.md) · Requires reviewed evidence from [M16](M16-transfer.md) and a selection decision · Branch `M18`

**Demonstration.** Launch a capped multiworker run, interrupt a worker, resume from a checkpoint and inspect one discovery without opening the live database in Mathematica.

## Deliverables

- Profile the Studio before scaling. Use `neo` for CPU-intensive batches. Measure throughput, memory, storage, verification backlog and the cost of migrating useful programs across populations. Include a matched smaller-population run.
- Keep an independent fresh population alongside inherited ones. Record migrations, seeds, interpreter versions and scheduling choices. A coordinator assigns durable work IDs and commits completed evidence once. Bound queues, disk growth and verification retries.
- Freeze a campaign manifest specifying CPU, wall, memory and disk limits, checkpoint cadence, stop conditions, host permissions and how to resume. Stop on quota or integrity failures. Make local search independent of AI services. At phase boundaries provide compact review packets and wait for decisions on new research directions.
- Publish small versioned snapshots, a minimal reproducer for each claimed result and a cost report. Protect original dependencies and counterexamples. Keep large work files outside Git. Replay significant mathematical claims from a clean checkout before promotion.

## Acceptance

- [ ] A short rehearsal survives worker failure, duplicate delivery, corrupted checkpoints, low disk and cancellation. Recovery preserves committed results and accounting.
- [ ] An archived discovery replays independently of the running population. Check that an unattended phase starts no AI or paid API calls.

**Decision.** Continue only within the reviewed envelope. A larger archive alone is insufficient evidence of progress. Record whether to continue, change one ingredient, or pause while retaining the library.

**Optional Wolfram view.** Open a completed snapshot locally, inspect verified yield per resource, diversity, unresolved claims and family history, then select a lineage for a reproducible report.
