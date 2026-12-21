# Does putting formula operands on a common scale help evolution?

The [initial pilot](orbit-feature-pilot.md) fed all quantities directly into min, max, addition, subtraction and multiplication. Some of these quantities are fractions. Others are counts. A min or max of differently scaled operands can simply duplicate one column on much of the data. The hypothesis is that comparable scales expose additional useful combinations.

For each outer training set, transform each raw feature into either a standard score with training mean and population standard deviation, or an empirical midpoint rank between −1 and 1. Apply the identical fitted transformations to the validation rows. [Scikit-learn 1.7.2 StandardScaler](https://scikit-learn.org/1.7/modules/generated/sklearn.preprocessing.StandardScaler.html) implements the first transformation. Rank scaling maps a value to the mean of the fractions of training observations strictly less than and less than or equal to it, then transforms that fraction to [−1,1]. Constant columns remain constant in training and cannot enter a formula. All formula fits use the same training-only GO residuals. The original forest sees the raw 38 columns plus three constructed columns. Only the constructed features use the transformed operands. The five search seeds, six final forest seeds, five outer and five inner family folds and 64-proposal budgets are exactly as in the original pilot. The raw search is rerun as a control.

| Operand scale / search | Mean first hits | Equal-family accuracy | Distinct new orders of 75 | Fixes / regressions vs GO |
|---|---:|---:|---:|---:|
| Raw GO only | 26.33 | 0.8370 | — | — |
| Raw / random | 26.10 | 0.8274 | 67 | 17 / 24 |
| Raw / evolved | 25.67 | 0.8015 | 39 | 13 / 33 |
| Standard / random | 26.13 | 0.8222 | 75 | 16 / 22 |
| Standard / evolved | 26.13 | 0.8193 | 73 | 17 / 23 |
| Rank / random | 26.03 | 0.8230 | 74 | 14 / 23 |
| Rank / evolved | 25.60 | 0.7970 | 69 | 8 / 30 |

The standardized operands increased the distinct new orders and yielded a mean first-hit score 0.47 higher than the original evolved search. Its matched random search performs equally well on first hits and slightly better on family accuracy. Both still trail the 38-input GO forest. Rank scaling similarly increases novelty of orders but does not raise the score. With the original forest seed 10017, standardized evolution scores 27, 27, 26, 26, 25 across five searches, while raw evolution scores 24 every time. Raw random scores 25, 25, 24, 24, 24 and standardized random scores 25, 27, 24, 26, 24. All other seeds reuse the same 28 exclusive cases and 15 families. This is another development-only sensitivity result with no new proof or coverage gain. The 990 reserved cases remain untouched.

## Reproduction

Python 3.13.9, NumPy 1.26.4, SciPy 1.16.3 and scikit-learn 1.7.2.

```sh
python3 -B experiments/OrbitFeatureScaling.py --workers 4 | cmp results/orbit-feature-scaling.json -
```

The [script](../experiments/OrbitFeatureScaling.py) asserts reproduction of the raw first-hit and distinct-order counts from the original pilot. The [report](../results/orbit-feature-scaling.json) stores all constructed expressions, scores and case-level fixes and regressions. Review is pending.
