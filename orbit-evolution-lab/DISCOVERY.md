# M13 · Discovery on 19 unresolved machines

[Milestone](milestones/M13-rediscovery.md) · [Frozen plan](protocol/discovery.json) · [Wolfram guide](wolfram/README.md#read-the-m13-results) · [Snapshot](examples/discovery.json) · [Archive](examples/m13/)

**Stop this configuration.** Five methods tried to prove eventual repetition from every nonnegative input. They completed all 95 scheduled slots. None returned a proof, even late. All 19 machines remain unresolved here. The strongest diagnostic is how seldom the search reached claims beyond the known limits of one proof technique.

![The M13 discovery explorer showing the five methods on machine 315](wolfram/discovery.png)

## What the search could reach

Consider a weighted sum of overlapping windows of the binary input, with possible corrections at the two ends. The proposed argument compares the score after a delay with the score several ticks later. It needs a universal inequality. A single counterexample defeats it.

Of **143,755 weighted attempts**, 143,275 were in a range already excluded by earlier work. The remaining 480 attempts represented just **75 distinct machine-and-claim combinations**. Each of these has a checked counterexample recorded under `outside` in its slot. We counted the complete translated claim including scanner rows and parameters. Even distinct combinations might be mathematically equivalent.

| Method | All attempts | Weighted attempts | Outside earlier range | Distinct outside within method |
|---|---:|---:|---:|---:|
| Fixed | 10,355 | 10,260 | 0 | 0 |
| Random | 684,538 | 86,050 | 0 | 0 |
| Directed | 401,016 | 8,993 | 69 | 69 |
| Reset | 608,096 | 19,478 | 206 | 6 |
| Inherit | 593,429 | 18,974 | 205 | 6 |

Reset and Inherit reached exactly the same six combinations. Directed reached a disjoint 69. All 75 used delay four. This count is a retrospective diagnostic. The frozen success criterion was a checked proof. One pass with one task order cannot rank search methods or establish the value of inheritance.

### Machine 315

[Reset](examples/m13/02-Reset.json) and [Inherit](examples/m13/02-Inherit.json) spent 409 attempts between them on the same five weighted claims outside the old range. Two seeds, 5 and 16, refute all five. For example, 119 attempts used ordinary bit length with delay four, gap one and an earlier-value threshold of four. Starting at 5 gives

```text
tick       0   1   2   3   4   5
value      5   8  12  18  27  38
bit length 3   4   4   5   5   6
```

The delayed value 27 exceeds the threshold. The next tick increases the bit length from five to six. The proposed inequality fails even though this orbit later cycles. The whole argument depends on remembering the exact obligation that failed. Two programs producing the same sampled values can have opposite verdicts, as the [321 regression](tests/test_discovery.py) illustrates.

### Why the old exclusion applies

Let $P$ be the score, $y=F^j(x)$ the value after delay $j$, $k$ the gap and $e$ the extra threshold bits. The [M11 weighted rule](oel/driver.py#L35-L53) requires

$$P(F^k(y)) \le P(y) \quad \text{whenever } y \ge 2^{k+e}.$$

For $k+e\le 6$ this includes every $y\ge64$ reachable after the delay. For the 19 target tables, [SmallMachineWeightAudit.excluded](../lean/SmallMachineWeightAudit.lean#L260-L282) rules out the latter condition for positive prices on windows up to four bits, delays zero through three and gaps one through four. [SmallMachineMethodAudit.any_delay](../lean/SmallMachineMethodAudit.lean#L106-L135) removes the delay restriction on 1494, 14031, 11286, 23643 and 28724 because those maps are onto.

The application to the Python encoding is a paper argument. The [scanner cost update](oel/weighted.py#L43-L72) with $2^h$ entries reverses the order of bits within a complete window relative to the [Lean index](../lean/SmallMachineWeightAudit.lean#L15-L34). This permutes the prices. Charges on the first $h-1$ incomplete windows and the first full bonus depend only on the low $h$ bits. The last bonus depends only on the high $h$ bits. Both corrections are allowed. Words shorter than $h$ are unrestricted. A one-entry table gives constant prices for both one-bit windows, with a possible constant end charge. These facts justify the sufficient range tested by [old_window_range](discovery_report.py). The Python mapping and the run totals have no new Lean proof.

The [biased fresh generator](oel/generate.py#L71-L98) uses delays 0–2, gaps 1–3 and at most 16 prices on its dedicated weighted branch. That entire branch lies inside the earlier exclusion here. Other typed draws and edits need separate checks. We did not prefilter any of these cases. The 75 counterexamples outside this range say nothing about other choices of weights, thresholds, windows or proof rules.

## What ran

[Claude’s critique](https://github.com/smangano/numlogic/commit/62c45a3) favored trying the unresolved machines first. We [froze the order and settings](https://github.com/smangano/numlogic/commit/46111ee) before opening a slot. The 14 rapid cyclers and five apparent growers from [the original census](../notes/small-machine-methods.md#individual-witnesses) occupy 11 M10 groups. These names describe limited observations. All are previously explored. None of the 990 reserved scanners was a target.

The five methods ran concurrently in separate processes on the 32-core Mac Studio. Each position completed before the next began. All methods saw the same machine order and a common random seed at each position. Fixed ignores the seed. Workers received only the six transition rows, method, random settings, CPU allowance, probes and allowed library. Directed and Inherit each carried only their own versioned helpers. No calibration program, old claim or verdict entered the search.

* Fixed exhausted the 545-entry grid on every machine. Each of the other 76 slots reached its 20 CPU second allowance. The last attempt in each timed slot earned no credit.
* Of 2,297,434 attempts, 1,585,899 were unsupported, 694,007 screened, 17,451 independently refuted during search, 76 timed out and one exceeded the interpreter bit limit. The limit occurred in Random on 20358. The offline audit rechecked all screened witnesses. The 7,023 selected probe audits overlap other categories.
* Of the unsupported attempts, 1,585,766 lacked an exact translation, 76 reached an inconclusive typed producer and 57 were fixed correction failures. A narrow translator and a failed mathematical premise are different problems. The count alone cannot justify a new proof rule.
* Across typed slots the sum of within-slot distinct trees was 1,271,046. The corresponding count of distinct operation and sampled score sequences was 204,462. Scores stop at the first failure. Equal sequences cannot establish program equivalence or CPU wasted. Duplicates were charged in full.
* On the first machine, the two evolutionary methods agreed through their entire common prefix of 33,329 proposals. Later, 9,539 Inherit attempts and 6,747 Directed attempts named at least one dependency whose version matched an incoming helper. This counts overlaps. A locally regenerated helper can have the same identifier. There was no successful proof to remove a helper from and replay.

The [M12 background sample](BACKGROUND.md) remains separate. Supplied weighted proposals passed on 9/12 tables, binary on 7/12 and counter on 0/12. Every complete success was on a width success. The [four public references](milestones/M12-programs.md#four-supplied-programs), alternate proof of 25902, broken controls, escape controls and both M12 timing archives passed preflight. They earned no credit here.

### Time and verification

| Measurement | CPU seconds | Wall seconds |
|---|---:|---:|
| Search workers including children | 1,521.316 | Overlapping |
| Whole launcher including workers, setup and logging | 1,594.901 | 427.529 |
| Independent replay of raw logs | 1,233.534 | 345.390 |
| Separate compact reconstruction and comparison | 1,285.633 | 174.421 |

The launcher includes 4.982 seconds of generic Lean setup. Workers include 0.560 seconds of overrun. The searches, raw audit and separate compact reconstruction used 4,114.068 CPU seconds in total, excluding preflight, report generation and tests. The audits overlapped the search and one another. The raw and compact checks both use the M11 referee. They are independent of stored verdicts and share that implementation.

**Handoff.** The all-zero stopping rule ends this configuration. The three-task comparison is still paused at the [M12 ceiling](milestones/M12-programs.md#results-on-the-studio). There was no difficulty screen or inheritance score. Before spending more CPU, identify a concrete mathematical obligation the current language cannot express, check the literature and seek independent criticism. The current evidence does not justify tuning on the 19 and then treating them as new tests.

## Reproduce the checks

From `orbit-evolution-lab/` use the pinned [Lean toolchain](../lean-toolchain) and Python 3.15.2 for the original random stream. Standard library only. A new timed pass may reach a different number of proposals.

~~~sh
python3 -B protocol/freeze.py
python3 -B -m unittest discover -s tests
python3 -B discovery_report.py
python3 -B discovery_report.py --replay 02-Inherit
python3 -B discovery_report.py --replay all --jobs 8
~~~

The first report reconciles the [snapshot](examples/discovery.json), [checkpoint](examples/m13/checkpoint.json), individual summaries, evidence for weighted exceptions and audit records. The replay option regenerates the original programs, edits, parent IDs, scores, probe audits and packets using the recorded stream, incoming library, work count and final attempt. It checks the exported library and SHA-256 of the complete history without phase times. Position 02 is machine 315. For example, inspect [02-Inherit](examples/m13/02-Inherit.json).

The [production pass](https://github.com/smangano/numlogic/blob/d0d516293d7ef341239a2a1a640350dc4cbddd68/orbit-evolution-lab/discovery.py) wrote one compressed log per slot, about 298 MB in total. These remain local under `runs/oel13-46111ee/`. The compact archive in Git retains the raw file digests, seeds, helper libraries, final attempts and phase totals. The clock readings of individual proposals cannot be regenerated. The [independent audit](discovery_audit.py) replayed the full logs before publication. Its CPU cost includes cold replays and checkpoint validation. The separate compact reconstruction also reads the logs when comparing the original history digests.

### Runner

For a separately authorized replication use fresh directories. These commands document the procedure. They are not needed to inspect the published results.

~~~sh
python3 -B run_controls.py --out runs/controls --compare examples/review.json
python3 -B audit_calibration.py --proofs
python3 -B audit_calibration.py --directory examples/timing-repeat --proofs
python3 -B discovery.py --out runs/pass
python3 -B discovery_audit.py runs/pass --out runs/audit --jobs 8
python3 -B discovery_report.py --publish runs/pass runs/audit --examples runs/report --jobs 8
~~~

The audit may follow a live pass with `--follow`. It reads committed logs without submitting proposals. The launcher locks the output directory and records completed slots at each position. For an interrupted open run, use `python3 -B discovery.py --out runs/pass --resume` with the same code, settings and environment. A completed slot is never charged or credited twice. A lost in-progress worker without a complete log restarts from its original seed. In a real interruption document the unrecorded cost before comparing timings. A failed check, a closed run or a new proof blocks automatic continuation.

After launch we added automatic checking of the initial paired prefix and recovery of worker files written just before an interruption. The original run completed without interruption. We checked the prefix against the original logs. [Restart tests](tests/test_discovery.py) force an interruption on public controls, remove a checkpoint entry, recover it and compare with uninterrupted histories at equal work. [Raw](tests/test_discovery_replay.py) and [compact](tests/test_discovery_restore.py) tests also check altered lineage, evidence and deadline handling.
