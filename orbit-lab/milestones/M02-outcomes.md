# M02 · Explain why a run stopped

[Roadmap](../ROADMAP.md) · Requires [M01](M01-trace.md) · [Controls](../CONTROLS.md)

**User story.** I want to distinguish a slow descent from a repeated state or an exhausted resource budget.

Add an analysis command alongside the fixed-length trace. Accept a seed, inclusive descent deadline, optional longer observation horizon and maximum state bit length. Distinguish three fields in every report.

| Field | Meaning |
|---|---|
| Bounded answer | Did this start descend by the requested deadline? Return yes, no or unknown. |
| Witness | First strict descent tick and value, or first repeated state with entry tick and period, if observed. |
| Stop reason | Descent, repetition, horizon or bit limit. Include actual ticks evaluated. |

A longer follow-up may explain a miss. Preserve the answer at the original deadline. A repeated state before any descent allows an exact negative answer even when the deadline lies later. If a budget prevents a decision, preserve the last computed state. Do not infer unbounded growth from a large value.

The Python analyzer should accept a step function on nonnegative integers. The CLI supplies `Rule.step` from a validated rule file. Tests can pass the [bit-5 control](../../notes/orbit-feedback-design.md#a-hit-that-disappears-one-tick-later) directly, keeping the rule grammar unchanged.

## Acceptance

- [ ] Shortcut Collatz from 3 misses at tick 3 and passes at tick 4. Identity from 7 has period 1.
- [ ] The bit-5 test function starting at 64 reaches 96 at tick 32 and first descends to 1 at tick 33.
- [ ] Pair 15043 returns to 1,466 at tick 8. Pair 5638 at 1,008 misses by 64 and descends at 86. Report both facts in the same run.
- [ ] A bit limit reached before the deadline while doubling 504 produces an inconclusive answer. A limit reached after a fully observed miss leaves the bounded answer intact.
- [ ] Cross-check every event against the M01 traces on a small fixed set, including a cycle with a nonzero entry time. Record the test command and a sample report.
- [ ] Let the notebook jump to the recorded descent, repeat or budget cutoff. Show both the 64-step miss and the tick-86 descent without changing the original result.

**Stop here.** One rule and seed per analysis. [M03](M03-pairs.md) owns universal claims over a finite seed range.
