# Do width-axis and orbit-derived features help select a proof?

The earlier formula search combines arbitrary operands. Here we use candidate formulas based on the measurement definitions in [the M10 scanner implementation at db88403, lines 220–238 and 273–284](https://github.com/smangano/numlogic/blob/db88403/orbit-lab/orbitlab/scan.py#L220-L238). G compares neighboring circuit widths. O measures short exact orbits. Width trajectories and contrasts between flip counts have natural differences and averages that may expose patterns the randomized grammar overlooks.

Specify 64 candidates before running the comparison. For each of six G measurement types and three contrasts between the three flip measurements, form six summaries of the values from width 3 to 7: mean, least-squares slope, range, sum of absolute first differences, mean squared second differences, and the final first difference. This gives 54 candidates. Ten O combinations measure width-change frequency, peak and zero-run contrasts, zero-run fractions relative to peak plus one, and products with the repetition fraction. The O definitions are [here](https://github.com/smangano/numlogic/blob/db88403/orbit-lab/orbitlab/scan.py#L273-L284). The summaries only use the originally measured features. They carry no outcomes, IDs or additional inspection.

Each outer training set ranks the candidates by the original GO residual correlation, rejecting repeated orders or constants as in the [novel-order pilot](orbit-feature-novelty.md). On the structured pool the first distinct order is retained when two candidates match. Compare to random and evolved formulas with the same 64-proposal cap and exact-order rejection, constructed on training-standardized inputs as in the [scaling diagnostic](orbit-feature-scaling.md). Both random and evolution use five search seeds. Every final learner receives the raw 38 G/O columns and three selected new formulas. Fit both independent GO and exclusive conditional pair forests with six seeds. All validation is by entire family.

| Final learner | Candidate strategy | Original mean hits | Alternate mean hits | Original family accuracy | Alternate family accuracy |
|---|---|---:|---:|---:|---:|
| GO | No constructed features | 26.33 | 25.11 | 0.8370 | 0.7836 |
| GO | Structured | 25.33 | 25.21 | 0.7926 | 0.7866 |
| GO | Random | 26.13 | 25.30 | 0.8222 | 0.7885 |
| GO | Evolved | 26.23 | 25.39 | 0.8259 | 0.7912 |
| Pair | No constructed features | 26.83 | 25.63 | 0.8556 | 0.7963 |
| Pair | Structured | 25.33 | 25.54 | 0.8148 | 0.7957 |
| Pair | Random | 26.83 | 25.51 | 0.8615 | 0.7889 |
| Pair | Evolved | 26.73 | 25.54 | 0.8548 | 0.7899 |

The original folds substantially favored the unaugmented models over the structured pool. The structured search retained 52 distinct new training orders in every original outer fold and selected only summaries of G trajectories. The most frequent selected forms are variation in cone size change and curvature of old-top bit flips. The standardized, novelty-filtered evolution beat its random match by 0.10 first hits with GO while remaining below raw GO in the original folds. It slightly trailed random search on final pair forests.

We additionally tested the identical comparison on all 12 alternate partitions from the [stress test](orbit-feature-partitions.md). These repeat six final forest seeds and five search seeds within each partition. GO evolution's very small advantage versus random remains on average (+0.083 hits), and both beat raw GO slightly. The raw conditional pair forest outperforms every pair augmentation and averages more first hits than even evolved GO. Alternative partitions are repeatedly reused development cases, so the fractional improvements are descriptive. There are only 28 exclusive scanners in 15 families. These data do not establish a generalizable evolutionary benefit, more proofs, or increased coverage. The 990 reserved cases remain untouched.

## Reproduction

With Python 3.13.9, NumPy 1.26.4, SciPy 1.16.3 and scikit-learn 1.7.2, run

```sh
python3 -B experiments/OrbitFeatureStructured.py --workers 4 | cmp results/orbit-feature-structured.json -
python3 -B experiments/OrbitFeatureStructured.py --workers 4 --alternate | cmp results/orbit-feature-structured-alternate.json -
```

The [script](../experiments/OrbitFeatureStructured.py) reads the frozen development CSV. The [original-fold report](../results/orbit-feature-structured.json) includes every selected feature and rejection count, all scores, and case-level gains/losses relative to the same-seed raw learner of the same type. The [alternate-fold report](../results/orbit-feature-structured-alternate.json) stores per-run scores and gain/loss counts. Independent review is pending.
