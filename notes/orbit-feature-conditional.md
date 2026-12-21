# Does searching for conditional choice errors help feature evolution?

The original residual objective is estimated on every row, including the 314 cases where neither proof returns. The [direct choice diagnostic](orbit-feature-objective.md) suggests that fitting an exclusive-choice classifier can perform slightly better than independent success-probability fitting. Can feature search also benefit from looking only at its choice errors?

Use the same formula grammar, train-only standardization, 64-proposal budgets and final raw GO augmentation from the [scale diagnostic](orbit-feature-scaling.md). The all-row residual is the earlier GO prediction error. For the alternate objective, estimate each outer training row's C-choice probability using the pair forest fitted on exclusive choices in each inner family fold. Subtract it from the row's C success indicator. Compute the absolute weighted correlation between each proposed formula and this residual, assigning zero weight to both- and neither-success rows. The second alternate objective weights the exclusive rows to give each training family equal total weight. Both variants draw operands from the same active columns of the full outer training set. All residuals are calculated separately inside the outer training families. This follows the pairwise solver classification idea of [SATzilla2012, p. 1, step 8](https://www.cs.ubc.ca/labs/algorithms/Projects/SATzilla/SATzilla2012final.pdf#page=1) and is a diagnostic choice of search score. It differs from SATzilla's cost-sensitive fit.

Fit the final original GO forest and the exclusive conditional forest both with and without the best three proposed formulas. Use six fixed final forest seeds and five search seeds, reuse the same family folds, and compare random and evolution with matched proposal counts.

| Final model | Search residual | Random mean hits | Evolved mean hits | Random family accuracy | Evolved family accuracy |
|---|---|---:|---:|---:|---:|
| GO | — | 26.33 | 26.33 | 0.8370 | 0.8370 |
| GO | All | 26.13 | 26.13 | 0.8222 | 0.8193 |
| GO | Exclusive | 25.80 | 25.80 | 0.8119 | 0.8148 |
| GO | Exclusive, family weighted | 25.70 | 25.53 | 0.8126 | 0.8015 |
| Pair | — | 26.83 | 26.83 | 0.8556 | 0.8556 |
| Pair | All | 26.83 | 26.70 | 0.8615 | 0.8526 |
| Pair | Exclusive | 26.77 | 26.63 | 0.8615 | 0.8511 |
| Pair | Exclusive, family weighted | 26.87 | 26.80 | 0.8637 | 0.8593 |

The final conditional pair forest is less sensitive to the constructed features than GO. Family-weighted random search adds a net one first hit across 30 runs over the paired raw family-fold baseline. It fixes five and regresses four choices. Its corresponding evolved search fixes five and regresses six. Neither search comes close to establishing a reliable gain. The six seeds and five searches repeatedly evaluate the same 28 exclusive scanners. The [partition stress test](orbit-feature-partitions.md) already shows modest conditional-model benefits vary with the outer partitions. No new proof or coverage gain appears and the 990 reserved cases remain excluded.

## Reproduction

Run with Python 3.13.9, NumPy 1.26.4 and scikit-learn 1.7.2.

```sh
python3 -B experiments/OrbitFeatureConditional.py --workers 4 | cmp results/orbit-feature-conditional.json -
```

The [script](../experiments/OrbitFeatureConditional.py) loads the original CSV only. The [report](../results/orbit-feature-conditional.json) saves each formula, every score, and case-level gains/losses compared with the same-seed raw model of that type. Review remains pending.
