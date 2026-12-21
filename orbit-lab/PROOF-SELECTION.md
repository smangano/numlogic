# M10 · Choosing a proof search

[Notebook](wolfram/OrbitLab.nb) · [Saved predictions](wolfram/proofs/predictions.json) · [Outcomes](wolfram/proofs/report.json) · [Design and review](milestones/M10-proof-selection.md) · [Prior art](../PRIOR_ART.md#selecting-a-proof-search-from-the-generator-circuit-and-orbits)

**A better first choice can still leave the same number of machines proved.** In this development run the best fixed first choice returned 16 proofs. The generator plus orbit features (GO) chose a successful first method on 27 machines. With time to try the other method after a miss, either fixed order already recovered all 29 available proofs.

The reusable product is a local loop. Measure each scanner, try both proof methods independently, verify successes in Lean, save the evidence and compare classifiers. Refit on the saved labels whenever you change the learner. After the tools are installed the loop needs no network, API key, AI tokens or human intervention.

## See it in Wolfram

In **Choose a proof search**, try 315 and 321 on input 21 in the [interactive scanner](wolfram/README.md#choose-a-proof-search). The state transitions agree. Two retained emissions differ and the outputs are 32 and 42. Those machines were set aside before fitting.

Select **Open M10 example**. Inspect the C and P predictions for 21164 and 39633. Select **Reveal outcomes** to see the evidence. The GO model chose P for 21164 when only C returned, and C for 39633 when only P returned. Inspect 39627 for a case where either choice works. The [three bundled files](wolfram/proofs/) provide the viewer data. Generate a full run below for certificates, observations and refitting.

## Run unattended

Use the full repository on macOS or Linux, Python 3.9 or later and the [pinned Lean toolchain](../lean-toolchain) with `leanchecker`. Use a new directory for each run. From the repository root, enter `orbit-lab/` once.

~~~sh
cd orbit-lab
python3 -B -m orbitlab proofs runs/controls --seconds 10
python3 -B -m orbitlab proofs runs/development --phase development
python3 -B -m orbitlab proof-fit runs/development --output runs/refit
~~~

The default learner is a shallow decision tree implemented in the standard library. To include random forests and gradient boosting, use a Python environment with scikit-learn. The example used Python 3.13 and scikit-learn 1.7.2. Either run the whole comparison or reuse existing measurements.

~~~sh
python3 -B -m orbitlab proofs runs/ensemble --phase development --ensembles
python3 -B -m orbitlab proof-fit runs/development --ensembles --output runs/ensemble-refit
~~~

For a bounded first batch, add `--max-new 100` to a new proof job. Resume with the same Python executable and `python3 -B -m orbitlab proofs runs/development --resume`. Use the actual job directory. Each committed scanner counts, including width passes. Interrupted partial scanners run again. Source or configuration changes require a new measurement job. Changing the learner alone is possible with `proof-fit`. Refit times exclude the original label collection cost.

**Reserved evaluation.** The optional command `python3 -B -m orbitlab proofs runs/reserved --evaluate runs/ensemble` uses the development selection, its budget and the same runtime. Models are fitted on development data only. Keep the reserved groups untouched while revising the experiment. Every run uses the same partition. Rerunning the command cannot create a fresh test set. The example here leaves it unopened.

## What the program measures

One scanner reads the low bits first, drops its initial emission and finishes with two zero inputs. The [population builder](orbitlab/proof_data.py) enumerates 4,176 canonical tables. It joins families differing by state names or starting state and also joins machines computing the same integer tick. For the latter, repeatedly split scan states by the two output bits and the two successor classes until stable. The two classes reached from the initial state determine the tick because its first emission is discarded. Labels remain specific to individual tables.

The resulting 1,245 groups give 51 retired scanners, 3,135 development scanners and 990 reserved scanners. The [split](milestones/M10-proof-selection.md#m10a--do-we-have-a-choice-worth-predicting) uses the smallest code in each group. Related examples stay together. Each development prediction uses a tree trained outside its group's fold. The five folds also guide learner selection, so these are exploratory scores.

1. The [width checker](PROOF-BOUNDARY.md#which-machines-and-which-proof) first checks two exact inequalities. It handled 2,792 development scanners. The comparison concerns the remaining 343 in 139 groups.
2. [C](../lean/SmallMachineCredit.lean) corrects word length with a final state. [P](../lean/SmallMachineCost.lean) assigns weights to short windows of bits. The [search adapter](orbitlab/proof_search.py) tries three depths and 540 price settings respectively in fixed order. Each gets a separate clock for measurement. A success requires a proof of [eventual repetition from every nonnegative input](../lean/SmallMachineBound.lean), a successful axiom audit and Lean kernel replay.
3. By default each search gets twice the largest median of five control timings per method and scanner pair, using 2574, 2457 and 1710. An explicit `--seconds` bypasses calibration. CPU time includes child processes. The limit is checked between candidates and after subprocesses. An operation can overrun, but a late proof earns no credit. The separate wall guard catches stalled processes.
4. The learner gets only its [permitted views](orbitlab/scan.py). G summarizes circuit extensions from three through eight inputs. B describes the eight-input circuit. O samples every seed from 0 to 31 for 16 exact ticks without wrapping. No proof search output or table identifier is a feature.
5. Each [model](orbitlab/proof_models.py) estimates the probability of a checked return separately for each method. The lower mean squared error on development folds wins per view. Both estimates can be small. The larger score determines the first choice, with ties using the better training order. The [policy comparison](orbitlab/proof_policy.py) replays recorded CPU times, charging features and amortized batch prediction time against one shared allowance. A failed attempt leaves only the remaining time for the second search. These are schedule estimates, not fresh deployment timings.

## Development results

On the Studio the full ensemble run took **61.1 seconds elapsed** including setup, calibration and storage. Width checks used 9.60 CPU seconds, both proof searches including replay used 27.35, all observations used 0.27 and fitting plus validation predictions used 2.09. A basic tree refit on saved data took **0.61 seconds elapsed** with no new Lean calls. These timings describe one host. The per-search allowance was 2.128 seconds.

| Outcome within budget | Scanners | Groups represented |
|---|---:|---:|
| Only C | 13 | 8 |
| Only P | 15 | 7 |
| Both | 1 | 1 |
| Neither | 314 | 127 |

There were zero timeouts. Groups can occur in several rows. Exhaustion means the specified search finished without a certificate. Errors block scoring. No negative result here excludes a different proof or establishes escape.

| First choice | Checked on first attempt | Checked including fallback |
|---|---:|---:|
| Always C | 14 | 29 |
| Always P | 16 | 29 |
| R · raw transition fields | 17 | 29 |
| K · circuit gate counts | 25 | 29 |
| G | 24 | 29 |
| B | 24 | 29 |
| O | 18 | 29 |
| GB | 26 | 29 |
| GO | 27 | 29 |
| BO | 24 | 29 |
| GBO | 25 | 29 |

These counts cover **all 343 eligible scanners**. GO's 27 first hits among the 29 successes say nothing about distinguishing solvable cases from the 314 misses. GO is a comparison noticed after examining seven views. The preselected GBO model tied K on first hits. A basic tree alone scored 17 first hits for GO. The [chosen learner](wolfram/proofs/selection.json) for GO was a random forest.

R and K predict which method to prefer using a weighted comparison on the training fold. The weight is the difference in time to a proof, charging the whole budget for a miss. They ignore exact training ties. The report also includes a seeded random order, two simple rules (`flush` and `growth`) and fixed schedules. For example, `P-25` starts with up to a quarter of the clock for P. `C-100` tries C and spends any unused time on P.

The best fixed order already attained the union. Simulated total CPU time was 26.49 seconds for C first, 26.38 for K, 26.59 for GO and 26.64 for GBO, excluding common width checks. The small differences do not establish practical savings. Neither the ten-family target per exclusive side nor the five-point coverage target was met. The software remains useful for checking a proposed improvement against simple alternatives.

## Evidence and limits

- `manifest.json` records the full split and digest, source hashes, versions, controls and budget. `state.sqlite` holds checkpoints. `proofs/` contains Lean source for checked results.
- `features.json` contains the allowed measurements and their costs. `attempts.json` has the width decisions and both searches for each eligible scanner. `complete.json` hashes the published data files. Use trusted local runs. Hashes detect accidental changes.
- `selection.json` freezes the learner choices and baseline. `predictions.json` is the blind notebook input. `report.json` records outcomes, per-method calibration, scheduling estimates and descriptive family resampling intervals. The notebook opens outcomes separately.
- The original [design](milestones/M10-proof-selection.md) also discussed independent replication, timing sensitivity, a separately certified cycling subgroup and break-even deployment analysis. This development exercise makes no claim on those questions. A timing replay cannot show how a new search, future workload or different machine size would behave.
