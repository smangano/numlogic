# Reference cases and evidence

[Roadmap](ROADMAP.md) · [Original audit](../experiments/OrbitFeedbackAudit.py) · [Claude’s follow-up](../claude/review/checks/feedback_survivors.py)

These are public development examples. Keep them out of any future blind evaluation. Pair numbers refer to one-based positions in the historical sample and may change under other generators.

Use the [witness guide](WITNESSES.md) to replay any retained pair, inspect the original edit and distinguish a later descent, a closing cycle or a width cutoff. The [Wolfram Notebook](wolfram/README.md#inspect-a-witness) includes all five reference pairs below.

## Definitions

The seed is the state at tick zero. A first descent occurs at the first positive tick with state **strictly below the original seed**. Reaching the original seed again is a repeat. A fixed point has period one. The bounded test at width $n$ and deadline $D$ asks whether every integer $2 \le x < 2^n$ descends by tick $D$, inclusive. Width never truncates later states.

A pair qualifies when both rules pass the smaller test. A hit means exactly one passes the larger test at the same deadline. A complete trace without descent through $D$ refutes that bounded guarantee. An earlier resource cutoff can leave it unknown. An exact repeated state before descent certifies a cycle without descent for this deterministic rule.

## Small regression cases

| Source | Expected observation | Error this catches |
|---|---|---|
| Shortcut Collatz at 3 | 3 → 5 → 8 → 4 → 2. First descent at tick 4. | Wrong odd step or comparing with the previous state |
| Identity at 7 | 7 → 7. Period 1, no strict descent. | Treating equality as descent |
| [Bit 5 at 64](../notes/orbit-feedback-design.md#a-hit-that-disappears-one-tick-later) | 64 climbs to 96 and reaches 1 at tick 33. | Treating a deadline as divergence |
| [Three shifts](../notes/orbit-feedback-design.md#a-control-that-defeats-every-small-orbit-classifier) | All histories below 8 agree. At 8 the three next states are 6, 4 and 12. | Assuming unseen behavior is identifiable |
| [Pair 3729](README.md#the-first-demonstration), seed 504 | 504 → 1,008 → 2,016 → 4,032. The neighbor returns 0. | Losing an edit through simplification |
| Pair 15043, seed 1,466 | First return at tick 8 without prior descent. | Mistaking a cycle for growth |
| Pair 5638, seed 1,008 | No descent by 64. First descent to 0 at 86. | Ending the diagnosis too early |
| Pair 16813, seeds 561 and 4,009 | First descents at 33 and 78 respectively. The latter reaches 1,447 at tick 78. | Confusing one witness with the all-seed result |
| Pair 3533, seed 1,225 | 1,225 → 19,705 → 315,385 → 5,046,265. | Confusing a large value with a proof of escape |

The [board review](https://github.com/smangano/numlogic/commit/c60230b) and [correction](https://github.com/smangano/numlogic/commit/7b920fb) supply the longer follow-up. Among the nine examples left by the 64-step filters, two rules pass by 1,000, five have cycling witnesses and two have written growing-block arguments. Keep the reasons and their evidence attached to each example. A later check never rewrites the original 32-step observation.

### Rules for the small tests

These simplified forms let the first milestones build fixtures without generating 20,000 pairs. Use the original unsimplified trees for the historical replay. The columns select the branch by the parity of the current state. The operators follow Python integer conventions.

~~~text
Case       Odd                       Even
Shortcut   ((x+x+x)+1)>>1            x>>1
15043      x>>7                      7+((x>>5)^(x+x))
5638       (x<<6)&((x>>1)<<2)        (7|x)|((x>>6)+(x^7))
16813      (x|6)<<6                  ((x>>7)+x)>>4
3533       (x&(x>>7))|((6^x)<<4)     (x&5)^1
~~~

Use the bit-5 example as a test function for the evaluator. Its conditional can be tested independently of the generator's parity-only branches.

### Three shifts

The [first](examples/shift-1.json), [second](examples/shift-2.json) and [third](examples/shift-3.json) rules compute `(x >> 1) | ((x >> 3) << a)` for `a` equal to 1, 2 and 3. Below 8 each one just halves the state, rounding down. No trajectory starting there can leave that range.

~~~sh
python3 -B -m orbitlab compare examples/shift-1.json examples/shift-2.json --small-cutoff 8 --cutoff 16 --deadline 32
python3 -B -m orbitlab compare examples/shift-2.json examples/shift-3.json --small-cutoff 8 --cutoff 16 --deadline 32
~~~

Run these from `orbit-lab/`. Only the second pair is a hit. From 8 the third rule visits 12, 14, 15 and then 15 again. The pairs share a family ID and have different pair IDs.

### Original paired rules

The five public pairs below preserve the original expression trees from the [seed-1219 replay](#historical-replay). Both members passed at width 8. **A** missed the 32-tick guarantee at width 12 and **B** passed. These labels reveal the historical result, so exclude them from observer inputs. The original parent can be either member. Use the explicit links for existing unsuffixed A files.

| Pair | Proposal | A | B | Original edit direction | Change from A to B |
|---|---:|---|---|---|---|
| 3533 | 24,392 | [A](examples/3533.json) | [B](examples/3533-b.json) | B → A | Odd branch AND becomes addition |
| 3729 | 25,823 | [A](examples/3729-a.json) | [B](examples/3729-b.json) | B → A | XOR of the two copies of x becomes addition |
| 5638 | 39,524 | [A](examples/5638.json) | [B](examples/5638-b.json) | A → B | Even branch changes `5 \| (x \| 3)` to `5 & (x \| 3)` |
| 15043 | 107,716 | [A](examples/15043.json) | [B](examples/15043-b.json) | A → B | Even branch shifts right by 6 instead of 5 |
| 16813 | 120,713 | [A](examples/16813.json) | [B](examples/16813-b.json) | B → A | Odd branch changes the second `x \| 6` to `x & 6` |

For 16813 A, changing only the seed changes the answer at deadline 64. Seed 561 first descends to 166 at tick 33. Seed 4,009 first descends to 1,447 at tick 78. B reaches zero on the first step from either seed. The [fixture tests](tests/test_controls.py) check these events and the single edit in each pair.

~~~sh
python3 -B -m orbitlab compare examples/16813.json examples/16813-b.json \
  --small-cutoff 256 --cutoff 4096 --deadline 64 --horizon 96 --focus-seed 561
~~~

With both traces focused on the passing seed 561, the full comparison still records A's misses at 4,009, 4,011, 4,013 and 4,015. Compare the first entry of `parent.misses` with the [saved witness](tests/fixtures/16813-at-64.json). Omit `--focus-seed 561` to see both orbits from 4,009.

## Historical replay

The [M05 driver](HISTORICAL.md) runs the quick check or full comparison from `orbit-lab/`. The [Wolfram browser](wolfram/README.md#browse-the-historical-replay) opens the saved full result offline.

These commands already run from the repository root. The first two reproduce the original sample and audit. The third reports what happened at longer deadlines.

~~~sh
python3 -B claude/review/checks/feedback_target_baselines.py
python3 -B -m experiments.OrbitFeedbackAudit
python3 -B claude/review/checks/feedback_survivors.py
~~~

Use the [historical generator at 839ca97](https://github.com/smangano/numlogic/blob/839ca97/claude/review/checks/feedback_target_baselines.py), random seed 1219, widths 8 and 12 and deadline 32. Check the whole sequence of filters, including the early sample.

| Stage | Expected result |
|---|---:|
| First 128 eligible pairs | 781 proposals and 1 hit |
| Entire run | 144,383 proposals and 20,000 distinct eligible pairs |
| Larger test | 80 hits |
| Flags from 24 structured larger seeds | 59 hits and 2 false positives |
| Hits missed by those probes | 21 |
| Of those, still split at 64 steps | 16 |
| Of those, no failing seed itself fixed | 9 |

The original feasibility target was eight hits among the first 128. The correct outcome of this replay is to stop before training. The full sample is retained for historical comparison.
