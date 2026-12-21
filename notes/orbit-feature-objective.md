# Can a direct choice objective improve proof order?

The original GO forest predicts C and P success independently, even though neither works on 314 of 343 development scanners. A direct choice objective can concentrate fitting on the cases where the order matters. This diagnostic reuses the exact five outer family folds, 38 G/O columns and six forest seeds (10017–10022) from the [feature pilot](orbit-feature-pilot.md). Families are assigned before filtering any outcomes. The models make predictions for every validation row. The 990 reserved cases were excluded.

[Algorithm selection in SATzilla2012, p. 1, offline step 8](https://www.cs.ubc.ca/labs/algorithms/Projects/SATzilla/SATzilla2012final.pdf#page=1) already fits cost-sensitive classifiers to pairs of solvers. The following models are small applications of this principle. The family-weighted variants give each observed training family equal total weight within the population being fitted. They use the same maximum tree depth, minimum leaf size and tree count as GO. Logistic regression uses training-exclusive standardization and fixed L2 regularization with C=1. Time-pair labels each training case by which order saves the greater CPU time under the archived runs. Its weights are proportional to that absolute difference, averaged to one, and it drops zero differences.

| Model | First hits for six seeds | Mean first hits | Equal-family accuracy | Mean saved CPU (s) |
|---|---|---:|---:|---:|
| GO | 27, 27, 27, 27, 26, 24 | 26.33 | 0.8370 | 0.9823 |
| RF of C−P difference | 28, 27, 27, 27, 25, 28 | 27.00 | 0.8815 | 0.9858 |
| RF of C−P difference, family weighted | 27, 27, 25, 27, 25, 27 | 26.33 | 0.8519 | 0.9747 |
| RF on exclusive choices | 27, 27, 27, 27, 26, 27 | 26.83 | 0.8556 | 0.9881 |
| RF on exclusive choices, family weighted | 27, 27, 25, 26, 26, 25 | 26.00 | 0.8222 | 0.9834 |
| Logistic on exclusive choices | 27, 27, 27, 27, 27, 27 | 27.00 | 0.8667 | 0.9899 |
| Logistic on exclusive choices, family weighted | 27, 27, 27, 27, 27, 27 | 27.00 | 0.8667 | 0.9899 |
| Time-pair RF | 27, 26, 26, 27, 26, 27 | 26.50 | 0.8333 | 0.9885 |

The baseline reproduces all six GO first-hit counts. Fixed C and P have 14 and 16 hits respectively. Difference RF corrects six and introduces two misses across the six paired runs. Conditional pair RF corrects three and introduces none. Logistic corrects four and introduces none, but its repeated runs reuse identical deterministic predictions and its first-hit count equals GO at the original seed. Only 28 exclusive rows in 15 families influence the hit count. These limited development comparisons give some motivation for optimizing the choice directly in a feature search. They do not establish a better generalizing selector. Timing savings here mean the archived CPU time of the skipped second proof per first hit, summed over all 343 rows. They exclude the costs of inspection, fitting and policy evaluation. All methods still recover the same 29 archived proofs using the two-method fallback.

## Reproduction

Python 3.13.9, NumPy 1.26.4, SciPy 1.16.3, scikit-learn 1.7.2.

```sh
python3 -B experiments/OrbitFeatureObjective.py | cmp results/orbit-feature-objective.json -
```

The [report](../results/orbit-feature-objective.json) includes per-seed fixed and regressed cases and the fixed-order baselines. The comparison is an exploratory continuation of the existing pilot. Independent review remains pending.
