# M12 · How often do the supplied rules work elsewhere?

[Design](milestones/M12-programs.md#how-often-does-a-producer-succeed-on-a-random-table) · [Frozen proposals](protocol/calibration.json) · [Harness](background.py) · [Saved results](examples/background.json) · [Checks](tests/test_background.py)

## Results

We gave each producer the same twelve random development scanners. The numerator counts tables with at least one checked proof of eventual repetition within twelve CPU seconds. The cold rerun with 50 probes reproduced every full and partial count in the [12-probe baseline](examples/v1/background.json). Every sampled table stays in the denominator. The width split uses the two [M10 width comparisons](FIXED.md#what-a-positive-result-checks).

| Producer | All tables | Width passed | Width failed | Partial only | Attempts | CPU seconds |
|---|---:|---:|---:|---:|---:|---:|
| Binary rank | 7/12 | 7/9 | 0/3 | 0 | 18 | 1.633 |
| Counter | 0/12 | 0/9 | 0/3 | 6 | 24 | 2.160 |
| Weighted words | 9/12 | 9/9 | 0/3 | 0 | 12 | 53.047 |

There were zero timeouts and zero unsupported slots. Every slot without a full proof had an explicit counterexample to each submitted premise. Such a witness leaves the machine's actual behavior undecided by these attempts. We tested these particular proposals only. With three cases in the harder group, the sample gives little information about success across that group.

The counter result illustrates why the lab retains partial evidence. After each failed counter claim we separately checked the run contraction and the terminal return. Five tables passed a terminal test alone. One table, 8097, passed contraction above floor one. Its terminal claim fails at input 1. The orbit starts $1 \to 2 \to 3 \to 3$, so ticks one and three differ. A table with a partial result counts once in the partial column and earns no full proof credit.

The weighted proposal used ordinary length and a one-tick gap. Its successes coincided with the two-test width screen on this sample. The propositions differ. The width screen uses a delay, a longer gap and a six-bit floor. The weighted check used a fresh Lean build and kernel replay. Python finite checks cover the two other producers.

## Sampling and interpretation

The [M10 grouping function](../orbit-lab/orbitlab/proof_data.py#L40-L75) supplies 3,135 valid development tables. It already separates the retired pilot families and the 990 reserved tables. We excluded all 308 tables in the four groups containing the frozen M12 calibration controls. From the remaining 2,827 table codes in increasing order, `Random(1211).sample(codes, 12)` selected twelve without replacement. Sampling is uniform over eligible tables. Groups can have different sizes.

Each producer starts from scratch on each table and attempts its supplied claims in [the declared order](protocol/calibration.json). The first checked full proof ends that slot. The harness passes transition rows and the frozen probes to M11. Separate processes generate and check each proof. Width classification runs outside these slots. A successful partial check uses the same local obligations as M11. The joint binary product and the weighted rule offer no standalone partial verdict here.

The 36 slots and the width diagnostics took 57.417 CPU seconds and 57.816 wall seconds on Apple silicon, Python 3.15.2 and Lean 4.29.0. The per-producer totals include file operations within slots, fresh processes, child CPU and partial checks. The overall total also includes setup and width classification. Any late result earns no credit. Tool or replay errors stop the run.

Retire this sample from future search and inheritance. Keep these counts beside the rediscovery results, outside the scored schedules. They measure how broadly the supplied rules apply. To judge the chance of finding a proposal on the pilot targets, use random programs on those targets.

## Reproduction

Run from `orbit-evolution-lab/` with a fresh output directory.

~~~sh
python3 -B protocol/freeze.py
python3 -B background.py --out /tmp/oel-m12-background
python3 -B -m unittest discover -s tests -p test_background.py -v
~~~

The run saves `sample.json` before testing a table, a directory per sample index, producer and attempt, then `background.json`. Each attempt includes the supplied claim, generated evidence and record. Successful intermediate checks also save `partial.json`. The [committed summary](examples/background.json) contains protocol, population, sample and evidence hashes. The tests regenerate the sample and all packet hashes, check the width split, verify the finite verdicts and test late-result handling. Run the full harness for fresh Lean replays. Timings will vary.
