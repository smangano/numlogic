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

- [x] Shortcut Collatz from 3 misses at tick 3 and passes at tick 4. Identity from 7 has period 1.
- [x] The bit-5 test function starting at 64 reaches 96 at tick 32 and first descends to 1 at tick 33.
- [x] Pair 15043 returns to 1,466 at tick 8. Pair 5638 at 1,008 misses by 64 and descends at 86. Report both facts in the same run.
- [x] A bit limit reached before the deadline while doubling 504 produces an inconclusive answer. A limit reached after a fully observed miss leaves the bounded answer intact.
- [x] Cross-check every event against the M01 traces on a small fixed set, including a cycle with a nonzero entry time. Record the test command and a sample report.
- [x] Let the notebook jump to the recorded descent, repeat or budget cutoff. Show both the 64-step miss and the tick-86 descent without changing the original result.

**Stop here.** One rule and seed per analysis. [M03](M03-pairs.md) owns universal claims over a finite seed range.

## Handoff 2026-12-19

**Complete.** Verified [aaad43f](https://github.com/smangano/numlogic/commit/aaad43f) in a fresh checkout on macOS ARM64. The [Python analyzer](../orbitlab/analysis.py) accepts a deterministic step function. The [CLI](../orbitlab/__main__.py) emits an [analysis report](../README.md#analyze-one-orbit) with an optional M01 trace. The [Wolfram panel](../wolfram/README.md#analyze-a-run) keeps the report fixed while moving the cursor.

From `orbit-lab/` run

~~~sh
python3 -B -m unittest discover -s tests
/usr/bin/python3 -B -m unittest discover -s tests
python3 -B -m orbitlab analyze examples/5638.json --seed 1008 --deadline 64 --horizon 96
python3 -B -m orbitlab analyze examples/15043.json --seed 1466 --deadline 64
python3 -B -m orbitlab analyze examples/3729-a.json --seed 504 --deadline 3 --max-bits 10 --include-trace
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script wolfram/build.wls
"$kernel" -noinit -noprompt -script wolfram/test.wls --driver --frontend
git diff --exit-code --stat
~~~

The last analysis command returned

~~~json
{
  "format": "orbit-lab.analysis.v1", "rule": "Pair 3729 A", "seed": "504",
  "deadline": 3, "horizon": 3, "max_bits": 10, "answer": "unknown",
  "witness": null, "stop_reason": "bit_limit", "ticks": 2, "last_state": "2016",
  "trace": {"format": "orbit-lab.trace.v1", "rule": "Pair 3729 A", "states": ["504", "1008", "2016"]}
}
~~~

- Python 3.15.2 and 3.9.6 each passed 39 tests. The [event tests](../tests/test_analysis.py) check prefixes against M01, including 2 → 3 → 4 → 3 with entry at tick 1 and period 2. They also compare the analyzer with complete histories on all 256 maps of four states, across 46,080 combinations of map, seed, deadline, horizon and width.
- Rule 5638 returned `no` at deadline 64 with first descent to zero at tick 86. Rule 15043 returned `no` after observing eight steps, with entry at zero and period eight.
- Wolfram 15.0.1 passed 47 integrated checks. The notebook rebuilt without changes. In a separate copy of only `wolfram/`, `"$kernel" -noinit -noprompt -script test.wls` passed 24 standalone checks. Tests executed saved button actions and rendered the explorer and analysis panel. Live clicks and file dialogs were not automated.

**Decision for M03.** A width stop retains the first oversized state. A cutoff exactly at the deadline settles a miss because that state is known. A cutoff earlier leaves the answer unknown. Use `.answer` for the bounded test. For each miss or unknown, retain the seed, deadline, horizon, bit limit, actual ticks, last state, `stop_reason` and `witness` (including a missing witness). A late descent, repetition, completed horizon and late width cutoff can all answer `no`. Only repetition before any descent certifies that this deterministic orbit will never descend. Keep the evidence attached when saving a pair hit.

## Review follow-up 2026-12-19

[PR #5](https://github.com/smangano/numlogic/pull/5) adds [both original members of five control pairs](../CONTROLS.md#original-paired-rules), including 16813, and a distinct gray label for `unknown`. The [M05 brief](M05-baseline.md) records the sweep timings. The [CLI guard](../README.md#analyze-one-orbit) now permits 65,536 actual steps by default. On `x + 1` from $2^{4000}$ at deadline 100,000,000, it exited with status 2 and empty standard output before the next step. An execution error must never be counted as a bounded miss.

Rerunning the commands above gave 43 Python tests on each version, 48 integrated Wolfram checks and 25 standalone checks. The additional [validator suite](../wolfram/test-analysis.wls) passed under Wolfram 15.0.1 and Mathics3 10.0.1. In a temporary copy, changing the early cutoff test from `tick < d` to `tick <= d` made the suite fail at the deadline boundary as expected.
