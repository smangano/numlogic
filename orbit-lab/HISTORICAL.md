# Reproduce the historical experiment

[Project guide](README.md) · [Wolfram browser](wolfram/README.md#browse-the-historical-replay) · [Reference table](CONTROLS.md#historical-replay) · [Original decision](../notes/orbit-feedback-design.md#what-survived-the-checks)

**The software check passes. The proposed learning experiment stops.** Of the first 128 eligible pairs, only one was a hit. The minimum was eight hits and eight misses within 4,096 proposals. Use this public sample for development only.

## Run the quick check

Use Python 3.9 or later in `orbit-lab/` within the repository. No installation is required.

~~~sh
python3 -B -m orbitlab historical --quick
~~~

Expect `verified: true` and `feasible: false`. The driver took 781 proposals to find 128 distinct pairs in which both rules pass the small test. It rejected 583 parents, 66 edits and four duplicates. The one hit was pair 24, proposal 123, with first failing seed 3,641.

## Replay the full historical screen

Use fresh filenames. Both files are optional. With neither option the command prints the checks, counts, checksum and phase timings.

~~~sh
mkdir -p runs
python3 -B -m orbitlab historical --full --output runs/historical.json --records runs/eligible.jsonl
~~~

- `--output` writes one portable `orbit-lab.historical.v1` JSON summary. Open it with **Choose summary…** in the notebook. The [bundled full run](wolfram/historical.json) has 82 rows, one for each hit or false positive. Each has the original trees, edit, identifiers, both totals, first misses and focused traces from the ordinary [comparison engine](orbitlab/comparison.py). The initial deadline and horizon stay at 32. Later evidence is separate. A quick summary has one row.
- `--records` saves all verified eligible pairs as JSON Lines in order. Each line includes the one-based pair and proposal numbers, original trees in parent-to-child order, earliest failing seeds (`null` for a pass), which members the probes caught, filter results and any longer histories expressed as seed and event pairs. The file contains answers and rule source. Keep it away from blind observers. The full file is a local artifact.
- `records_sha256` covers the exact bytes of the complete records file, including final LF, even if the file was omitted. This checksum and the sampled seed lists are pinned for quick and full runs. They exclude timings and runtime metadata. All three historical source files must match their pinned SHA-256 values after CRLF normalization.

## Verify the general evaluator

The historical screen checks every eligible pair against the original scripts. Its default run calls the [general comparison engine](orbitlab/comparison.py) only for the rows saved in the notebook. Add `--check-all` to repeat the exhaustive general comparison for every eligible pair, including those where neither the screen nor the probes found a split.

~~~sh
python3 -B -m orbitlab historical --quick --check-all
python3 -B -m orbitlab historical --full --check-all
~~~

| Mode | Pairs checked by the historical screen | General comparisons | Rows saved |
|---|---:|---:|---:|
| `--quick` | 128 | 1 | 1 |
| `--quick --check-all` | 128 | 128 | 1 |
| `--full` | 20,000 | 82 | 82 |
| `--full --check-all` | 20,000 | 20,000 | 82 |

For each comparison the driver checks the ordered rule trees, both small passes, the larger test result on each side, both earliest failing seeds, the hit decision and zero unresolved starts. A disagreement stops the run with a targeted [replay command](#diagnose-a-difference), even on an otherwise unsaved pair. The single-pair command already runs the general engine.

New summaries record the option in `manifest.check_all` and the number of general comparisons in `comparisons_checked`. The latter also appears on standard output. The option leaves the selected rows and ordered record checksum unchanged. The bundled 52-second run predates these fields and used the default coverage. Both historical modes start at the beginning. [M04 tests SQLite restart and recovery](RUNS.md#pause-and-resume-seven-proposals) separately.

## What the filters mean

For each start from 2 to 255, each rule must reach a value strictly below that **start** by step 32 inclusive. A **hit** means exactly one member also passes on every start through 4,095. All intermediate states are exact integers. The probe sees only 24 selected larger starts and flags a pair if it finds failures on exactly one side.

The full run produced 20,000 eligible pairs from 144,383 proposals. Of 80 hits, the probe caught 59. It also flagged two pairs where **both** members fail.

| Pair | First parent miss | First child miss | Which member did the probe catch? |
|---|---:|---:|---|
| 2571 | 2,285 | 325 | Child |
| 19093 | 2,558 | 3,967 | Parent |

Of the 21 missed hits, 16 still split at 64 steps. Nine remain after removing cases where any original failing seed is itself fixed. For these nine the driver follows **every** original failing seed up to 20,000 steps or the first state wider than 4,000 bits. A separate exact check asks whether the failing rule passes with a deadline of 1,000.

| Cases | What longer observation establishes |
|---|---|
| 5638, 16813 | All the failing starts eventually descend. The latest descents are at steps 86 and 78 respectively. In 16813 the *first* failing seed already descends at 33. |
| 13991, 15043, 15761, 17145, 19737 | At least one witness repeats without descent. Pair 15761 reaches a fixed point later. In 17145, 19 starts cycle and one descends. |
| 3533, 3729 | The observations reach a bit limit. Separate written arguments establish growth for [1,225 in 3533](https://github.com/smangano/numlogic/blob/c60230b/MESSAGE_BOARD.md#L8501) and [504 in 3729](../notes/orbit-feedback-design.md#why-504-doubles-forever). |

The total of two growth annotations checks how many matching references were attached. It cannot establish growth by itself. Both annotations require the original tree and seed. Python checks the doubling conditions for 3729 and the [finite bit window for 3533](WITNESSES.md#why-a-finite-check-works-for-3533). A bit limit alone leaves escape unresolved.

### Check the doubling argument for 3729

Following [Claude’s review](https://github.com/smangano/numlogic/pull/10#discussion_r4990137223), the driver also [checks the hypotheses](orbitlab/historical_evidence.py) of the [existing argument for 504](../notes/orbit-feedback-design.md#why-504-doubles-forever) before attaching the 3729 growth annotation. Run `python3 -B -m orbitlab historical --pair 3729` to repeat the check.

For the exact A tree, the output is `(2*x) & ((x << 6) ^ (x + 7))`. Write `x = s << k` for positive seed `s = 504` and any integer `k >= 0`. The checker verifies three facts about set bits.

1. The lowest three bits of `s` are zero. Adding 7 to any such `x` sets just those bits without a carry.
2. The ones of `s` and `s << 6` are disjoint. Their XOR retains every one.
3. Together these blocks cover every one of `s << 1`.

Shifting both blocks by the same `k` preserves disjointness and coverage. The low three bits remain separate. The final AND therefore returns `s << (k+1)`, which closes the induction. The [tests](tests/test_controls.py) reject a changed tree and failures of each bit condition. Withholding the certificate leaves the recorded bit-limit event intact. This check covers the cited seed. The other eight capped starts of 3729 carry no individual proof annotation.

## Diagnose a difference

~~~sh
python3 -B -m orbitlab historical --pair 3729
~~~

This prints the two records and a focused comparison. Each sampler advances from seed 1219 through the requested eligible pair. It skips the larger sweeps for earlier pairs. This check recovers proposal 25,823, parent B and child A, and first child miss 504. The parent reaches zero after one tick. The first child step doubles 504 to 1,008.

The command exits with status 0 for agreement. On disagreement it exits with status 1 and prints an `orbit-lab.historical-mismatch.v1` diagnostic. If requested, `--output` also saves the diagnostic. The first unequal pair includes both versions, the ordered input trees, the manifest and a targeted replay command. Run it from the same checkout and interpreter. Population-wide checks such as the final random draws require the original quick or full command. Usage errors, missing sources and failed source checks give status 2. A changed historical script requires restoring the pinned version or explicitly reviewing a new reference.

## How the replay works

The `feedback-1219` profile in [historical_sample.py](orbitlab/historical_sample.py) reproduces [the generator at 839ca97](https://github.com/smangano/numlogic/blob/839ca97/claude/review/checks/feedback_target_baselines.py). It draws an edit only after the parent passes. It retains the first occurrence of an unordered pair and keeps its original edit direction. The generator, edits and two samples of 64 starts share one random stream. These two samples are drawn **after** the last eligible pair, so they differ between the quick and full runs. The structured probe has 24 distinct starts because both alternating-pattern constructions agree.

A separate isolated Python process runs the pinned sources through [the reference adapter](orbitlab/historical_reference.py). It uses the original [audit sampler](https://github.com/smangano/numlogic/blob/6b37b99/experiments/OrbitFeedbackAudit.py), generator arithmetic and [follow-up](https://github.com/smangano/numlogic/blob/c60230b/claude/review/checks/feedback_survivors.py). Only source bytes checked against the pins are loaded. The driver compares both trees, direction, proposal position, first misses and probe results for **every** pair. It checks both filters for each hit and all 522 longer histories and 1,000-step decisions for the final nine.

The driver binds validated tree operations to functions once per cached expression. Each historical tick gains at most 21 bits, from three levels each adding at most seven bits. The 64-step check therefore stays within 1,356 bits for 12-bit starts. Bounded screening can stop at the first failure without building trajectories. Every saved comparison is checked again with the ordinary evaluator, including both earliest failures. The long histories use the event analyzer with a separate width budget.

This fixed historical replay starts from the beginning on each invocation. The [resumable SQLite driver](RUNS.md) retains its independent indexed streams and zero-based proposal indices. The historical command stops at the [M05 filters](milestones/M05-baseline.md). Scoring and ranking belong to M06.
