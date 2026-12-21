# Did the first evolved features help choose a proof?

**No improvement in this development check.** The [M10 GO forest](https://github.com/smangano/numlogic/blob/db88403/orbit-lab/PROOF-SELECTION.md) used the growth of a Boolean circuit and short integer orbits. We added three formulas chosen to explain its prediction errors and trained it again. Across five searches the revised forest always lost three correct first choices. Changing the forest seed weakened that pattern.

## What changed

The [input](../results/orbit-feature-input.csv) contains 343 development scanners. C corrects word length, P assigns weights to short bit patterns. A hit means the first method returned a Lean-checked proof in the saved M10 run. Neither search worked on 314 scanners. One scanner accepted both. **Only 28 scanners in 15 families distinguish the choices.** We reused the development folds. The 990 reserved scanners stayed out of the experiment.

| Features with the original forest seed | First hits out of 343 | Correct among 28 exclusive cases | Mean squared probability error over both methods |
|---|---:|---:|---:|
| Original G and O | 27 | 26 | 0.01753 |
| Add three from random search, five runs | 25, 25, 24, 24, 24 | 24, 24, 23, 23, 23 | 0.01977 |
| Add three from evolution, five runs | 24 every time | 23 every time | 0.01985 |

For the last column, lower is better. Random search corrected 39633 once. Evolution kept both original errors, 21164 and 39633, and missed 1674, 14036 and 14246. The first two new misses belong to one family. All searches could only change the order of C and P. This test cannot create a new proof or demonstrate faster end-to-end execution.

## What the formulas actually did

After seeing the errors, we counted distinct orderings of the training rows, including ties. A decision tree can split on a threshold between adjacent values. Reversing the entire order interchanges the two sides. If a formula exactly repeats the ordering of an existing feature in either direction, it supplies no new threshold partition on those rows.

For example, in outer fold 1, search seed index 1, the three evolved formulas produced these columns.

| Column | Same 272 scanners | Same four scanners |
|---|---:|---:|
| Existing change in reachable states from width 4 to 5 | 0 | 2 |
| First evolved formula | 0 | 1 |
| Second evolved formula | 0 | 1 |
| Third evolved formula | 0 | 2 |

Over five folds and five searches, evolution contributed **39 new orderings in 75 slots** after removing duplicates within each selected triple and matches to the original features. Random search contributed **67**. The counts are local to each training fold and search. New orderings need not help. Repeated orderings can also affect how often a forest samples a split. These observations alone cannot establish the cause of the errors.

A second check kept the learned formulas fixed and changed only the final forest seed from 10017 to 10018 through 10022. With 10019 every version hit 27. With 10022 the original hit 24 and evolution hit 24 to 26. Across the six forest seeds and five paired searches, evolution beat random search twice, tied 15 times and lost 13 times. These reuse the same cases and are descriptive comparisons.

## How to reproduce it

From the repository root, with Python 3.13, NumPy 1.26.4 and scikit-learn 1.7.2, run

```sh
python3 -B experiments/OrbitFeaturePilot.py | cmp results/orbit-feature-pilot.json -
```

The [script](../experiments/OrbitFeaturePilot.py) reads the frozen CSV. The [report](../results/orbit-feature-pilot.json) includes every selected formula, error list and follow-up check. Given the original local M10 study directory, reproduce the snapshot with `python3 -B experiments/OrbitFeaturePilot.py --extract orbit-lab/runs/m10-study`. A fresh timing run can differ. Times only break equal prediction scores using the faster order on training rows. The original GO probabilities matched all 343 saved predictions.

1. Keep the M10 five outer folds and the forest fixed. Exclude each outer validation family from every fitting and feature selection operation. Use five inner family folds to predict C and P on the training rows. Subtract the predicted C-minus-P difference from the actual difference of the two success indicators. A confident mistake produces a large signed error.
2. Rank candidate formulas by absolute correlation with that error, omitting the common normalization by the error norm. Each formula combines four G or O quantities using addition, subtraction, multiplication, minimum or maximum. Both procedures start with the same 16 candidates. In three more rounds of 16, random search draws fresh formulas. Evolution crosses the left and right branches of two of the best four candidates so far and redraws one term or operator. Repeats spend budget too.
3. Give both procedures their top three distinct nonconstant expressions. Fit the two forests again and predict the excluded families. Repeat for five search seeds. The outer scores never select formulas. The decision to study GO was informed by M10 itself, so this remains exploratory.

The [comparison by Virgolin et al., Algorithm 1 and §5](https://arxiv.org/pdf/1907.02260#page=5) uses matched search budgets and scores features by refitting. Here we used a cheaper error correlation score and refitted only after selection. [Scikit-learn's nested validation example](https://github.com/scikit-learn/scikit-learn/blob/1.7.2/examples/model_selection/plot_nested_cross_validation_iris.py#L68-L82) illustrates the separation of tuning and evaluation. [gplearn's implementation](https://gplearn.readthedocs.io/en/stable/_modules/gplearn/genetic.html) already prunes correlated feature pairs, optionally using ranks. We deliberately measured redundancy after the run. The [follow-up comparison](orbit-feature-novelty.md) rejects repeated orderings in both searches before retraining and also tests stricter rank correlation pruning.
