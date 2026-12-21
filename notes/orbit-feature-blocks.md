# What is carried by the old-top-flips measurements?

The [sparse-selector experiment](orbit-feature-sparse.md) repeatedly selects a G old-top-flips column. The G measurements are computed by [the pinned scanner code, db88403 lines 220–238](https://github.com/smangano/numlogic/blob/db88403/orbit-lab/orbitlab/scan.py#L220-L238). At each width `n` from 3 through 7, `old_top_flips` counts the fraction of changed values in the old top output bit across assignments of the new input, comparing to the previous width. This is one lens on extending width by one. It is a numerical observation from a Boolean circuit, not a proof condition.

Across the 343 development rows the ten pairwise Spearman correlations between the five widths are 0.928–0.986. On the 28 exclusive rows they range from 0.857 to 0.994. Each of the five original outer training sets nevertheless has five distinct training orders among these columns. Their maximum absolute Spearman association with any O column ranges from 0.351 to 0.385 when computed across the development rows. These are descriptive correlations. Similar orderings can help either learner, and correlated features make selecting a specific width unstable.

We evaluate a fixed set of representations using independent GO forests with the six original seeds and deterministic conditional logistic fitting. Compare raw G+O, G alone, O alone, each of six G measurement types with O and each type removed from GO. Then compare all five old-top widths without O, or each of the five widths individually with O, or their mean or slope with O. Two width-compressed representations use the means or final width of all six G types with O. Finally, eliminate repeated training orders or greedily eliminate ranks correlated above 0.95 on the outer training rows, using the original column order. No outcomes select a view inside this grid, so identifying the best after observing its outer scores is exploratory. The original five outer family folds are unchanged. The alternate/LOFO check focuses on conditional logistic, the single-width result of interest. All models use the same development snapshot and no proof search calls.

| Representation | GO forest mean first hits, original | Conditional logistic first hits, original |
|---|---:|---:|
| Raw GO | 26.33 | 27 |
| G alone | 24.33 | 26 |
| O alone | 16.67 | 24 |
| Remove G old-top block | 24.50 | 26 |
| O + G old-top block (five widths) | 26.17 | 27 |
| G old-top block alone | 25.83 | 27 |
| O + old-top at n3 | 22.17 | 28 |
| O + old-top at n4 | 23.67 | 28 |
| O + old-top at n5 | 23.33 | 28 |
| O + old-top at n6 | 23.67 | 28 |
| O + old-top at n7 | 23.17 | 27 |
| O + mean old-top over five widths | 23.17 | 28 |
| O + old-top slope | 19.17 | 26 |
| Unique original training orders | 26.50 | 27 |
| Rank correlation-pruned | 24.50 | 26 |

Removing the block reduces the raw forest's mean first-hit count more than removing any other G measurement type in this original comparison. Conditional logistic with just one old-top width and all O improves by one first hit in four of five widths. The more elaborate forest behaves worse on the same single-width representations. The apparent benefit belongs to a particular representation and learning algorithm. See the partition check below before drawing conclusions.

## Conditional logistic partition check

| Representation | Mean alternate hits (12 partitions) | LOFO hits |
|---|---:|---:|
| Raw GO | 25.67 | 24 |
| G alone | 23.75 | 23 |
| O alone | 21.92 | 23 |
| GO without old top | 23.75 | 24 |
| O + old-top block | 26.17 | 26 |
| Old-top block alone | 27.00 | 27 |
| O + old-top n3 | 25.17 | 26 |
| O + old-top n4 | 25.17 | 25 |
| O + old-top n5 | 25.25 | 25 |
| O + old-top n6 | 25.33 | 25 |
| O + old-top n7 | 25.08 | 26 |
| O + old-top mean | 25.33 | 26 |
| O + old-top slope | 23.25 | 25 |
| O + state changes | 26.67 | 27 |

Raw GO forest seed 10017 obtained 25.75 mean alternate hits and 26 LOFO hits in the earlier [partition test](orbit-feature-partitions.md). The single-width plus orbit logistic representation that hit 28 in the original folds falls behind full logistic on alternate partitions. The five-width old-top block alone attains 27 in all these development comparisons, a larger and more consistent signal than the constructed features. With 27 of 29 first hits and a total of only 28 exclusive rows, the differences compared with O alone are substantive in this development sample. The representation was identified after exploring many candidate views and should receive independent review before any claim of generalization. The comparison of one width plus O against multiple widths without O cannot isolate the incremental value of additional widths. The repeated partitions cannot establish significance or new proofs. All first-choice comparisons have the same archived fallback coverage. The two initial block stress jobs were stopped when numerical-library threading made them slow, then rerun successfully using conditional logistic only with the recorded environment settings below.

## Single-width comparison without orbit features

A final lightweight check fits deterministic conditional logistic with only the old-top-flips values, separately at each individual width and their mean, across the same original, alternate and LOFO partitions.

| Old-top representation | Original hits | Alternate mean hits | LOFO hits |
|---|---:|---:|---:|
| All five widths | 27 | 27.00 | 27 |
| Mean | 27 | 27.00 | 27 |
| n3 | 27 | 25.67 | 27 |
| n4 | 27 | 27.00 | 27 |
| n5 | 27 | 26.92 | 27 |
| n6 | 27 | 26.67 | 27 |
| n7 | 27 | 26.67 | 27 |

The single n4 measurement and mean equal the full five-width block's first-hit and family accuracy in these comparisons. This test does not establish that several successive width observations add predictive information. The specific width was noticed after comparing five choices on the repeated development labels. Its significance on new families is unverified. The [small script](../experiments/OrbitFeatureOldTop.py) and [report](../results/orbit-feature-old-top.json) supply the control.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B experiments/OrbitFeatureOldTop.py | cmp results/orbit-feature-old-top.json -
```

## Reproduction

Python 3.13.9, NumPy 1.26.4, SciPy 1.16.3 and scikit-learn 1.7.2. The [script](../experiments/OrbitFeatureBlocks.py) records each fixed representation and score in the [original](../results/orbit-feature-blocks.json), [alternate](../results/orbit-feature-blocks-alternate.json) and [LOFO](../results/orbit-feature-blocks-lofo.json) reports. The two latter runs restrict fitting to the deterministic logistic model and use single-thread numerical libraries to avoid excess process-level threading.

```sh
python3 -B experiments/OrbitFeatureBlocks.py --workers 4 | cmp results/orbit-feature-blocks.json -
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B experiments/OrbitFeatureBlocks.py --workers 2 --mode alternate --logistic-only | cmp results/orbit-feature-blocks-alternate.json -
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B experiments/OrbitFeatureBlocks.py --workers 2 --mode lofo --logistic-only | cmp results/orbit-feature-blocks-lofo.json -
```

The 990 reserved cases remain untouched. Independent review is pending.
