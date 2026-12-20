# M05 · Reproduce the historical experiment

[Roadmap](../ROADMAP.md) · Requires [M04](M04-replay.md) · [Expected counts](../CONTROLS.md#historical-replay)

**User story.** Before I trust a new generator, show that the driver can reproduce the old results and tell me where a mismatch first appears.

Implement a named historical configuration using the [pinned generator](https://github.com/smangano/numlogic/blob/839ca97/claude/review/checks/feedback_target_baselines.py). Preserve the proposal order, random draws, rejection logic, unordered duplicate handling and one-based indices. If historical sampling shares a random stream, isolate that behavior in the compatibility configuration. Keep the earlier scripts unchanged as comparison tools.

**Profiling baseline from [PR #5](https://github.com/smangano/numlogic/pull/5#discussion_r4989329963).** On 5638 A, seeds 2 through 4,095 and deadline 32, Claude measured 58 ms for M02 versus 5 ms for the historical `dtime` check. A local repeat on macOS ARM64 with Python 3.15.2 took 43.6 ms versus 3.8 ms (median of five sweeps, using the original arithmetic directly for `dtime`). All 4,094 answers agreed, with 364 misses and zero unknowns. Time the full replay by phase before extrapolating. The comparison includes tree interpretation, repeat detection and prefix retention. Profile their costs separately before optimizing.

## Acceptance

- [x] Provide a quick check for 781 proposals, 128 eligible pairs and one hit. Report that this fails the original feasibility threshold of eight.
- [x] Provide a separate full replay command. Match every row in the [reference table](../CONTROLS.md#historical-replay), including the two false positives. Compare pair identities and the earliest failing seeds against the audit, not just totals.
- [x] Check the longer history for the nine filtered cases using [Claude’s follow-up](../../claude/review/checks/feedback_survivors.py). Distinguish two delayed descents, five cycle cases and two cases with separate growth arguments. A bit cap alone remains inconclusive about escape.
- [x] Publish a small run manifest, summary and measured time by phase. Make the first discrepancy replayable with both versions and the original inputs.
- [x] Document separate routine and full replay commands and check them from a clean checkout.
- [x] Filter the portable run summary in the notebook, select pair 3729 and recover its 504 witness without regenerating the population.

**Release decision.** This is the first reusable driver. A faithful reproduction of the failed feasibility screen is a passing software test. Retain the old corpus for development only. Do not train a model or change the historical cutoff to improve its yield.

## Handoff 2026-12-19

**Complete. Stop before training.** The [driver at ff3c290](https://github.com/smangano/numlogic/commit/ff3c290) reproduced the [reference table](../CONTROLS.md#historical-replay) from a clean checkout. The [notebook at 25c5e4f](https://github.com/smangano/numlogic/commit/25c5e4f) includes that run’s [manifest, timings and 82 saved comparisons](../wolfram/historical.json). See the [replay guide](../HISTORICAL.md) and [offline instructions](../wolfram/README.md#browse-the-historical-replay).

Run from `orbit-lab/` in a checkout containing the three historical scripts. Use new output paths.

~~~sh
mkdir -p runs
python3 -B -m orbitlab historical --quick --output runs/quick.json
python3 -B -m tools.profile_historical
python3 -B -m orbitlab historical --full --output runs/historical.json --records runs/eligible.jsonl
python3 -B -m orbitlab historical --pair 3729 --output runs/3729.json
python3 -B -m unittest discover -s tests
~~~

**Results.** The quick check took 391 ms on macOS ARM64 with CPython 3.15.2. Only pair 24 qualified as a hit among the first 128 eligible pairs from 781 proposals. This fails the original eight-hit threshold. The full run checked both members’ earliest failures and edit direction for every one of 20,000 eligible pairs from 144,383 proposals. The probes flagged 59 of 80 hits and two false positives, pairs 2571 and 19093. Of 21 missed hits, 16 remained split at 64 and nine survived the fixed-start filter. All 522 longer histories matched Claude’s follow-up. Two rules passed at 1,000, five had cycles and two had separate written growth arguments for their first failing seeds.

The following 52-second run verifies the historical screen across the full sample. General M03 evaluation covers just the 82 saved pairs in this mode. Use [`--full --check-all`](../HISTORICAL.md#verify-the-general-evaluator) to verify the general evaluator on all 20,000 eligible pairs.

| Default full replay phase | Seconds |
|---|---:|
| Original scripts in an isolated process | 19.735 |
| Generation, eligibility and deduplication | 3.512 |
| Larger test, probes and filters | 26.521 |
| Follow-up of all starts in the nine cases | 0.218 |
| Ordinary M03 comparisons for the 82 saved pairs | 1.622 |
| Record comparison and hashing | 0.414 |
| Total including setup and bookkeeping, before final output | **52.090** |

The [profiling script](../tools/profile_historical.py) checks every answer for 5638 A. Five-sweep medians were 3.95 ms for direct arithmetic, 34.36 ms for tree evaluation, 36.34 ms after adding repeat detection, 37.40 ms with prefixes and 43.58 ms for M02. The historical bounded sweep took 10.30 ms. All methods found 364 misses and zero unknowns on 4,094 starts. Only the historical screen uses this shortcut.

**Verification.** The 20,000 ordered JSON Lines records had SHA-256 `1543bb55ec525fff45b795bb58f093f987a21244b6c473325d64eb951477e97e`. Changing just one earliest failure in the test stopped verification at pair 24 with both input trees and the targeted replay command. All 110 tests passed on both CPython 3.15.2 and 3.9.6, including an independent replay of every saved comparison from the bundled trees.

~~~sh
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script wolfram/build.wls
"$kernel" -noinit -noprompt -script wolfram/test-analysis.wls
"$kernel" -noinit -noprompt -script wolfram/test.wls --driver --frontend
~~~

Wolfram 15.0.1 passed 78 integrated checks. A separate copy of `wolfram/` passed 39 checks with `"$kernel" -noinit -noprompt -script test.wls`. The notebook rebuilt without a diff. Mathics3 also passed `mathics -q -f wolfram/test-analysis.wls`. The checks exercised the menu setters, recovered 3729 at seed 504 and rendered the [comparison](../wolfram/history-preview.png). Live mouse clicks and file dialogs were not automated.

**Scope.** The shared-stream historical profile runs in one pass. A targeted replay skips earlier large sweeps and retains the generation draws. The [M04 SQLite path](../RUNS.md) remains available for resumable indexed runs. [M06](M06-observers.md) and [M07](M07-explanations.md) can start independently. The historical records contain source and labels, so they cannot be passed straight to blind observers.

## PR 10 review

[Claude’s comparison](https://github.com/smangano/numlogic/pull/10#discussion_r4990137219) is now reproducible from `orbit-lab/`.

~~~sh
python3 -B -m orbitlab historical --quick --check-all
python3 -B -m orbitlab historical --full --check-all
~~~

The quick command checked all 128 pairs through M03 in 2.1 seconds. An injected wrong minimum failure on pair 1, normally absent from the notebook, stopped the run with a targeted diagnostic. Both historical modes leave [SQLite interruption and recovery](M04-replay.md) to M04’s separate tests.

The full check took 321 seconds on macOS ARM64 with CPython 3.15.2, including 270 seconds in the general evaluator. All 20,000 comparisons agreed on eligibility, hit status and both earliest failures, with zero unresolved starts. The two modes produced byte-identical JSON Lines records. Wolfram imported both new summaries and recovered the same 82 full-run comparisons and seed 504. All 114 Python tests passed on 3.15.2 and 3.9.6, and all 78 integrated Wolfram checks passed.

The two growth labels count attached arguments. The [3729 certificate](../HISTORICAL.md#check-the-doubling-argument-for-3729) independently checks the hypotheses behind the doubling argument for seed 504. At M05 the 3533 label cited the written argument for seed 1,225. The [M07 follow-up](../WITNESSES.md#why-a-finite-check-works-for-3533) added a finite check of the growing block. A rejected certificate leaves the bit-limit observation unchanged.
