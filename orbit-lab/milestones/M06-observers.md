# M06 · Measure what an observer can see

[Roadmap](../ROADMAP.md) · Requires [M05](M05-baseline.md) · Can run alongside M07

**User story.** I want to compare scoring rules fairly and see how much information each used.

Build an observer interface that accepts a blind case identifier, authorized starts and the resulting numerical histories. Implement three separately labeled access levels.

| Access | Permitted inputs | Example baseline |
|---|---|---|
| Small orbits | Sampled starts below the small cutoff, with their full states | Difference in maximum first descent time |
| Larger probes | Explicit additional starts with their own budget | The historical 24 structured starts |
| Source available | Original expression and edit | Folded-constant check from Claude’s follow-up |

Provide a random ranking control. For the historical examples, export per-rule summaries of descent times, peak bit length, repeats, merging and sensitivity to flipping one input bit. Define denominators, sampling, tie breaking and treatment of unfinished traces. Report counts of rules, seeds, ticks and exact label checks separately. Use the same eligible pool for comparisons.

## Acceptance

- [x] Remove identifiers carrying lineage, labels or edit details from blind inputs. Changing hidden fields while holding the transcripts fixed leaves scores unchanged. A request outside the allowed budget fails visibly.
- [x] The three-shift controls are indistinguishable to small observers below 8 and separable using 8. Keep large intermediate states visible even when starts are small.
- [x] Reproduce the 59 hits and two false positives with the larger probe policy. Show the list of seeds actually charged. Never describe those numbers as small-only prediction.
- [x] Produce a report with score definitions, costs, random reference and results by rule family. Include one hand-checkable example per metric.
- [x] Plot the stored summaries in the notebook. Select a point to inspect its permitted trace. Restrict label and lineage displays to the separate post-evaluation view.

**Stop here.** These are measurements on known examples. New cluster or prediction studies need the review in M08.

## Handoff 2026-12-20

**Complete.** The [measurement guide](../OBSERVERS.md) explains the budgets, scores, denominators and hand examples. The [saved report](../tests/fixtures/observers-full.json) comes from [b0aeb59](https://github.com/smangano/numlogic/commit/b0aeb59). The [notebook and gallery](../wolfram/README.md#explore-observer-measurements) were checked from [ecd58df](https://github.com/smangano/numlogic/commit/ecd58df).

Use new output directories under `orbit-lab/`. The third command takes an existing [M05 records export](../HISTORICAL.md#replay-the-full-historical-screen).

~~~sh
mkdir -p runs
python3 -B -m orbitlab observe --quick --output runs/quick
python3 -B -m orbitlab observe --full --output runs/full
python3 -B -m orbitlab observe --records runs/eligible.jsonl --output runs/reused
python3 -B -m unittest discover -s tests
~~~

**Coverage.** A clean checkout on macOS ARM64 with CPython 3.15.2 took 0.62 seconds for 128 pairs and 76.18 seconds for all 20,000 including M05 verification. Reusing the M05 records took 23.69 seconds. The two full runs produced byte-identical observations, outcomes, per-family results and gallery files. The reports distinguish fresh label checks from reused labels.

**Results.** Each policy ranked the same 20,000 pairs, including 80 hits. The small observer saw 32 ticks from 64 paired starts per member. It placed four known hits in the first 20. The independently charged 24 larger starts flagged 59 hits and two false positives at 2571 and 19093. Both members’ probe decisions matched M05 on every pair. The source check matched Claude’s 11 hits and 121 false positives. The random control had zero hits in its first 20. The exported `families.json` covers all 18,886 exact families, including 18,124 singletons. These descriptive counts do not validate a predictor on unseen cases.

**After [review](https://github.com/smangano/numlogic/pull/11).** Overall and by edit, the report adds the top 1%, expected hits under uniform tie-breaking at both cutoffs and AUC. Every saved score, rank, label and gallery selection matched the original run. The union of probe flags and the global small top 100 contained 69 hits and 85 non-hits. Nine of the ten extra hits survive any tie order. The [development report](../OBSERVERS.md#what-did-the-small-score-add) explains the selection and the earlier examination of these cases.

**Checks.** All 143 tests passed on both Python 3.9.6 and 3.15.2. The tests exercise the three-shift control, over-budget requests before the first tick, hidden metadata, full trajectories after a descent or repeat, exact states above 64 bits, separate random and tie-breaking orders, all permutations of a small tied group, undefined AUC and the correspondence between saved examples and their original M05 trees.

~~~sh
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script wolfram/build.wls
"$kernel" -noinit -noprompt -script wolfram/test-analysis.wls
"$kernel" -noinit -noprompt -script wolfram/test.wls --driver --frontend
~~~

Wolfram 15.0.1 passed 96 integrated checks and rebuilt the notebook without a diff. A standalone copy of `wolfram/` passed 52 checks with `"$kernel" -noinit -noprompt -script test.wls`. Mathics3 passed the analysis validator. Wolfram loaded all three 20,000-row files and matched the 64 cases in each blind gallery and the 96 cases in their post-evaluation union. The [scatter example](../wolfram/observer-preview.png) retains a 155-bit state from a small start. Tests exercised point selection, ties and rendering. Live mouse clicks and file dialogs were not automated.

**Limits and next step.** Opaque handles keep metadata out of the scoring interface. The mapping is reproducible and the cases are public. Keep the post-evaluation file separate. Finish [M07](M07-explanations.md) next. New clustering, prediction and training studies remain subject to [M08 review](M08-decision.md).
