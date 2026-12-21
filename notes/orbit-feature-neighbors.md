# Can nearest training families provide better proof choices?

A nearest-neighbor portfolio is a well-established algorithm-selection method. [Nikolić, Marić and Janičić, §3](https://www.cs.ubc.ca/labs/algorithms/EARG/stack/2011_AIreview11_Nikolic_SimplePortfolioForSAT.pdf#page=4) select the solver minimizing a penalty over the nearest training examples. Their normalized distance, used below as one of three alternatives, sums absolute feature differences divided by one plus the square root of the product of the two feature values. This portfolio uses PAR10. We instead maximize the archived first success count in the same small development comparison.

Evaluate three distances, three definitions of eligible neighbors and three neighborhood sizes (1, 3 and 5), for 27 fixed configurations. Fit all preprocessing only from the outer training rows. Standard distance is Euclidean distance after training-only standardization. The balanced distance averages the mean squared standardized distance within G and O, weighting the two views equally. ArgoSmArT distance uses the nonnegative original features directly.

- All: use all training rows, with C-minus-P success as a signed vote.
- Exclusive: keep only rows where precisely one method returned a proof.
- Family: use the closest eligible row of each exclusive family and give each of the closest families one vote. Average equally close rows. All methods include all exact neighbors tied at the final distance cutoff.

The main selector chooses among the 27 configurations by the family-balanced Brier error from five inner family folds. It fits each configuration's distance preprocessing inside the inner training split. The outer training set then predicts the entire excluded family fold with the selected settings, using the same training-time tie-break order as GO. We evaluate the original five outer folds, 12 alternate hash-based family partitions (20000–20011), and all 139 leave-one-family-out folds. These are exactly the [partition sensitivity diagnostic](orbit-feature-partitions.md) splits. The baseline is seed 10017 GO, the original comparator. Distances and neighbor counts do not need repeated stochastic forest seeds.

| Model | Original hits | Alternate mean hits | Alternate family accuracy | LOFO hits |
|---|---:|---:|---:|---:|
| GO seed 10017 | 27 | 25.75 | 0.806 | 26 |
| Nested chosen neighbors | 25 | 24.08 | 0.746 | 24 |
| Standard all, k=5 | 26 | 24.33 | 0.770 | 25 |
| Standard exclusive, k=3 | 26 | 24.08 | 0.791 | 24 |
| ArgoSmArT all, k=1 | 26 | 25.33 | 0.793 | 27 |
| ArgoSmArT family, k=3 | 26 | 24.58 | 0.765 | 25 |

The table includes the primarily specified nested selector and a selection of the fixed settings for illustration, including the best fixed ArgoSmArT configuration on the alternate folds. All 27 fixed configurations are recorded in the report. Their alternate mean first hits ranged from 18.58 to 25.33, so none improved seed 10017 GO across those partitions. The selected neighbor strategy performed worse than GO on all three comparisons. The fixed ArgoSmArT all-row 1-neighbor setting edges GO in LOFO only, and it was noticed after evaluating a grid of 27 settings. The LOFO nested choice selects that setting in 121 of 139 validation folds, but overall scores only 24. There is no robust evidence of improvement. All results reuse the 28 exclusive development cases, and the 990 reserved cases remain excluded.

## Reproduction

Run with Python 3.13.9, NumPy 1.26.4, SciPy 1.16.3 and scikit-learn 1.7.2.

```sh
python3 -B experiments/OrbitFeatureNeighbors.py --workers 4 | cmp results/orbit-feature-neighbors.json -
```

The [report](../results/orbit-feature-neighbors.json) contains each fixed configuration and the nested choice for each partition, case-level changes relative to seed 10017 GO, and the selected configuration per validation fold. The [script](../experiments/OrbitFeatureNeighbors.py) reads only the frozen CSV. Independent review is pending.
