# What can an observer see?

[Orbit Lab](README.md) · [M06](milestones/M06-observers.md) · [Historical controls](HISTORICAL.md) · [Notebook](wolfram/README.md#explore-observer-measurements)

**The two orbit scores answer different questions.** With only 64 small starts, the maximum-descent score put 4 known hits in its top 20. With permission to try 24 larger starts, the probe found 59 of 80 hits across the pool, plus two false positives. The probe directly tests beyond the small cutoff. Its results say nothing about how well small orbits alone can predict a split.

## Run the measurements

From `orbit-lab/`, use Python 3.9 or later. Choose a fresh output directory each time.

~~~sh
mkdir -p runs
python3 -B -m orbitlab observe --quick --output runs/quick
python3 -B -m orbitlab observe --full --output runs/full
~~~

Both commands start with the [M05 historical replay](HISTORICAL.md). If you already have its `--records` file, skip regeneration and the exact label checks.

~~~sh
python3 -B -m orbitlab observe --records runs/eligible.jsonl --output runs/reused
~~~

The command verifies the entire records file against a pinned M05 digest before it parses any trees. Only the unmodified quick and full files are accepted. A changed label, a partial file or a reordered population fails. On success the driver publishes the directory and prints the report as JSON. The numerical observations, scores, orderings and per-family results are the same in both paths.

| Output | Contents | Who can use it |
|---|---|---|
| `small.json` | Per-rule summaries and a 33-state trace from a permitted small start | Small-orbit viewer |
| `probes.json` | The same fields from the 24 larger starts, including the probe flag | Larger-probe viewer |
| `outcomes.json` | Scores, ranks, historical number, parent side, edit, family and exact label | Post-evaluation viewer |
| `report.json` | Pool, costs, charged starts, policy definitions, sampling seeds, results by edit and code version | Evaluation |
| `families.json` | Results for every exact [M03 family](README.md), keyed by `family_id` | Evaluation |
| `gallery/` | Compact examples of the two observation files and a separate outcomes file | Offline notebook |

The [notebook](wolfram/OrbitLab.nb) includes a [gallery](wolfram/observers/) from the full run. Each observer's gallery contains the 32 lowest random handles, then the 32 highest scores among other cases for that observer alone. Display ties use ascending handle. All 64 are stored in handle order. The post-evaluation file covers the union. This deliberate selection illustrates variation. **Use all 20,000 cases to measure rates.**

## Measurement plan

This is a replay of known development cases on the [M05 pool](HISTORICAL.md). Every policy ranks the same 128 or 20,000 distinct eligible pairs. The small policy uses the [paired-start design](../notes/orbit-feedback-design.md#smallest-useful-comparison), which differs from the original unpaired sample of 64. It makes four passes through bit positions 0 to 7. At each position, Python's `Random(1219)` chooses uniformly from the ascending list of unused starts in 2 through 255 with that bit clear and the corresponding neighbor still available. Use both starts, giving 64 distinct inputs. The larger policy separately uses the historical 24 structured probes. No draws change the original generator or the historical labels.

For each orbit policy, record tick zero and all 32 subsequent ticks on both rules, even past a descent or repeat. Never truncate intermediate states to the seed width. Charge each start on each rule in each case, including repeated rules across cases. Every listed start is mandatory, in order. Reject missing, extra or unfinished histories. Source scoring gets the two original trees and edit, with no numeric queries. Random ranking needs only the case handles.

Rank in descending score order. Compute the small score as the absolute difference in maximum first descent times. Use 33 for a miss. For the larger probe, award 25 points when exactly one member has any misses, then add the absolute difference in miss counts. The source score is one when exactly one tree contains a maximal constant subtree with folded value at least 256. Break ties consistently by shuffling the sorted opaque handles with seed 121902. The random control uses a separate permutation with seed 121901. Count hits among the first 20 in each ordering, or the entire group when smaller. Score before revealing labels. No model fitting, parameter tuning or claims about unseen data.

### What reaches a scorer

The [evaluator](orbitlab/observation_run.py) assigns reproducible 16-digit hexadecimal handles and swaps the two displayed sides using independent streams with seeds 121903 and 121904. The cases are presented in handle order. The [blind scorer](orbitlab/observers.py) gets an immutable `Transcript` containing just the handle, the `Budget` and two arrays of exact states. The evaluator checks the whole request before spending a tick. A scorer receives no callback into a machine.

The [source check](orbitlab/ranking.py) receives neutral rule names, the two trees, the edit and the small cutoff. It uses Claude's [folded-constant baseline](https://github.com/smangano/numlogic/blob/c60230b/claude/review/checks/feedback_survivors.py). Only the final value of a wholly constant subtree counts. A parity test depends on the state even when its branches are constant. The random control shuffles only handles. Once ranks are frozen, the evaluator joins the labels and checks both members' probe decisions against M05, including the original edit direction.

The fixed seeds make the mapping reproducible. These are public cases and the interface does not prevent someone from reconstructing the mapping. Give a blind observer only its own transcript. Keep the other policy's observations, the source, the outcomes, the family file and the M05 records separate. The notebook's blind importers accept only their permitted fields and checked start lists.

### Check the metrics by hand

Take starts 4, 5, 6, 7 and three ticks. Let A halve with rounding down. Let B send an odd state to 12 and halve an even state. This [test case](tests/test_observers.py) illustrates the arithmetic independently of the historical pool.

| Start | A, including tick zero | B, including tick zero |
|---:|---|---|
| 4 | 4 → 2 → 1 → 0 | 4 → 2 → 1 → 12 |
| 5 | 5 → 2 → 1 → 0 | 5 → 12 → 6 → 3 |
| 6 | 6 → 3 → 1 → 0 | 6 → 3 → 12 → 6 |
| 7 | 7 → 3 → 1 → 0 | 7 → 12 → 6 → 3 |

| Metric | A | B | How to check |
|---|---:|---:|---|
| Strict first descents | 4/4 | 4/4 | Compare each later value with its own start. Count the deadline tick. |
| Mean descent tick | 4/4 | 7/4 | B's first descent ticks are 1, 3, 1, 2. Divide the sum by successes only. |
| Maximum descent tick | 1 | 3 | The small score is the absolute difference, 2. |
| Peak bit length | 3 | 4 | Include tick zero and states after first descent. The value 12 needs four bits. Zero needs zero. |
| Starts with a repeat | 0/4 | 1/4 | Only B from 6 revisits a prior state within three ticks. |
| Synchronous mergers | 6/6 | 1/6 | Of six unordered start pairs, only 5 and 7 meet on B. Determinism makes meeting at any common tick equivalent to equality at the last tick. |
| Changes under a one-bit flip | 2/4 | 3/4 | Compare the two outputs at tick 1 on edges 4–5, 4–6, 5–7 and 6–7. Only 5–7 agree on B. |

A complete trace without descent contributes horizon plus one to the maximum and nothing to the descent sum. A mean with no successes or a rate with zero possible pairs is undefined. Count **all** one-bit edges in the authorized set, including ones beyond the constructed pairs. The full small policy has 77 such edges and 2,016 unordered pairs per member. The probe has 23 edges and 276 unordered pairs. Summaries store integer numerators and denominators. The saved trace is the first authorized start in list order attaining the member's peak bit length.

For a two-tick probe on those same four starts, B alone misses from 5. The split earns 5 points and the miss-count gap adds 1. For a source example, `2 << 6` folds to 128 while `2 << 7` folds to 256, giving a flag at the threshold. For the [random control example](tests/test_ranking.py), six handles ending in 0 through 5 receive ranks 2, 1, 6, 4, 3, 5. The random order never consults a trajectory.

## Full development report

The [saved report](tests/fixtures/observers-full.json) includes the exact ordered start lists. The 40,000 rule positions contain 37,007 distinct trees. Repeated trees incur charges at every position. A seed query buys all 32 ticks and the seed itself is free of tick charges.

| Access | Rule positions read | Seed queries | Ticks | Exact checks by scorer | Hits in top 20 |
|---|---:|---:|---:|---:|---:|
| Small orbits | 40,000 | 2,560,000 | 81,920,000 | 0 | 4 |
| Larger probes | 40,000 | 960,000 | 30,720,000 | 0 | 20 |
| Source available | 40,000 | 0 | 0 | 0 | 0 |
| Random order | 0 | 0 | 0 | 0 | 0 |

The shared evaluator uses 20,000 exact pair labels based on 40,000 rule verdicts. A fresh replay charges one logical label check per distinct eligible pair. Repeated verification within M05 is separate from observer queries. A saved records file needs zero new label checks. The explicit larger starts are 256, 257, 341, 384, 510, 511, 512, 513, 682, 768, 1022, 1023, 1024, 1025, 1365, 1536, 2046, 2047, 2048, 2049, 2730, 3072, 4094 and 4095.

The [structured probe](https://github.com/smangano/numlogic/blob/6b37b99/experiments/OrbitFeedbackAudit.py) reproduced the two false positives, 2571 and 19093. The source check caught 11 hits and flagged 121 non-hits. A binary flag count covers the entire pool. Top-20 counts depend on the ranking and tie order. These are single orderings of the entire pool, distinct from the original [averages over 400 smaller pools](https://github.com/smangano/numlogic/blob/839ca97/claude/review/checks/feedback_target_baselines.py).

| Edit | Pairs | Hits | Probe hits | Probe false positives | Source hits | Source false positives |
|---|---:|---:|---:|---:|---:|---:|
| Literal | 3,694 | 0 | 0 | 0 | 0 | 10 |
| Binary operator | 7,496 | 43 | 28 | 1 | 0 | 7 |
| Shift amount | 6,263 | 10 | 5 | 1 | 0 | 26 |
| Shift direction | 2,547 | 27 | 26 | 0 | 11 | 78 |

The same accounting is exported for all 18,886 exact families. A family fixes the edit kind and the entire ordered expression except the edited token. Group rankings restrict the original ordering to that group. Many families contain fewer than 20 pairs, so their top-20 counts simply cover the group. The original feasibility screen still fails. These observations do not establish predictive performance on fresh families.
