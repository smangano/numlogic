# Can a smaller set of raw features carry the choice signal?

The GO representation has 38 columns and only 28 development cases where the two methods have different outcomes. More complex construction has not helped reliably. We test whether a few selected raw features suffice, using the standard wrapper approach of [Kohavi and John, §2.3 and Figure 5, pp. 9–10 of the preprint](https://ai.stanford.edu/~ronnyk/wrappers.pdf#page=9). Their concern about selection overfitting and use of outer validation is discussed in [§7, pp. 31–32](https://ai.stanford.edu/~ronnyk/wrappers.pdf#page=31).

On each outer training set, rank every active original feature by the conditional logistic model's mean family-balanced Brier error across five inner family folds. Add the best, then repeat among all candidates adding one new feature, up to a subset of three. Evaluate each size and also choose the size with the minimum inner Brier error. Use conditional logistic on the chosen raw columns, with training-exclusive standardization and C=1, matching the [objective baseline](orbit-feature-objective.md). Compare 5 raw random triples drawn from the same active feature set with seed 100 × index + fold index. A depth-one conditional tree is tested on all active raw features and on a single column selected by the same inner Brier error. A depth-two tree with all columns is another control. Family membership only defines partitions and metric weights. Every prediction is made on a family absent from model fitting and selection. All methods use the frozen 343 development cases and evaluate the original partitions, the same 12 alternate partitions, and all 139 leave-one-family-out folds from the [partition stress test](orbit-feature-partitions.md).

| Model | Original hits | Alternate mean hits | Alternate family accuracy | LOFO hits |
|---|---:|---:|---:|---:|
| GO seed 10017 | 27 | 25.75 | 0.8056 | 26 |
| Raw conditional logistic | 27 | 25.67 | 0.8148 | 24 |
| All-feature stump | 26 | 22.75 | 0.7000 | 25 |
| Depth 2, all features | 26 | 21.00 | 0.6352 | 25 |
| Selected single-feature stump | 23 | 18.33 | 0.5444 | 14 |
| Forward size 1 | 24 | 23.00 | 0.7463 | 27 |
| Forward size 2 | 26 | 23.75 | 0.7611 | 26 |
| Forward size 3 | 26 | 23.50 | 0.7565 | 27 |
| Nested choice of size | 26 | 23.50 | 0.7565 | 27 |
| Random triples (five seeds) | 24.20 | 22.73 | 0.7269 | 24.00 |

The nested sparse logistic model improves over random triples. It loses to the original full models on the original and alternate partitions, but returns 27 first hits in LOFO compared with 26 for GO and 24 for raw logistic. This is a partition-dependent result. Selection of the simpler model is not a robust improvement on all the available partitions. Stumps selected by inner validation are particularly unstable.

The frequency of selecting at least one of the five `old_top_flips` features is striking. This measurement records how output bit positions change with input width in [the scanner's G measurement](https://github.com/smangano/numlogic/blob/db88403/orbit-lab/orbitlab/scan.py#L220-L238).

| Partition | Forward nested includes old-top flips | Single selected stump includes old-top flips |
|---|---:|---:|
| Original | 5/5 | 4/5 |
| Alternate | 52/60 | 28/60 |
| LOFO, all groups | 139/139 | 110/139 |
| LOFO, exclusive groups only | 15/15 | 9/15 |

On all 139 LOFO folds, the forward selector includes O.peak_bits in 138 and O.distinct_mean in 138. It chooses n6 old top flips in 121 folds, n4 in 17 and n7 in one. The width features are correlated and the training sets overlap heavily. These are selection frequencies, not independent samples of relevance. They do justify a direct block ablation on the already available development data. They do not establish that measuring every successive width yields more predictive information than a single measurement of the same pattern. No reserved scanners were accessed and no new proof or fallback coverage appears.

## Reproduction

Python 3.13.9, NumPy 1.26.4 and scikit-learn 1.7.2.

```sh
python3 -B experiments/OrbitFeatureSparse.py --workers 4 | cmp results/orbit-feature-sparse.json -
python3 -B experiments/OrbitFeatureSparse.py --workers 4 --mode alternate | cmp results/orbit-feature-sparse-alternate.json -
python3 -B experiments/OrbitFeatureSparse.py --workers 4 --mode lofo | cmp results/orbit-feature-sparse-lofo.json -
```

The [script](../experiments/OrbitFeatureSparse.py) reads only the frozen data. The [original](../results/orbit-feature-sparse.json), [alternate](../results/orbit-feature-sparse-alternate.json), and [LOFO](../results/orbit-feature-sparse-lofo.json) reports record per-method scores including case-level gains and losses relative to GO seed 10017. They record the nested features for each fold, with all raw feature choices in the original fold report. Review remains pending.
