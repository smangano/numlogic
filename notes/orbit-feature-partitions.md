# Does the direct choice improvement survive a different family partition?

The original [choice objective comparison](orbit-feature-objective.md) gave difference regression, conditional forests and logistic fitting slightly more first hits on average than GO. The original family assignment puts half of the exclusive cases in its first validation fold. Two of the other folds contain only C-exclusive or only P-exclusive cases. This is a plausible reason for sensitivity to the specific grouping. Test the same eight fitting methods and six forest seeds on 12 additional deterministic partitions, followed by holding out each family individually.

For alternate seed 20000 through 20011, sort the 139 families by SHA-256 of `seed/family` and distribute them round-robin across five folds. This changes only the outer fold. The leave-one-family-out (LOFO) test fits and predicts for all 139 families, including families with no proof return. Every corresponding training set is disjoint from the validation family by construction. All choices are made on the same frozen 343 development cases. No new model is tuned within this check and the 990 reserved cases are excluded.

| Method | Original hits | Alternate hits | Alternate family accuracy | LOFO hits | LOFO family accuracy |
|---|---:|---:|---:|---:|---:|
| GO | 26.33 | 25.11 | 0.7836 | 26.00 | 0.8000 |
| Difference RF | 27.00 | 22.01 | 0.7057 | 25.33 | 0.8148 |
| Difference RF, family | 26.33 | 21.89 | 0.7182 | 24.50 | 0.7741 |
| Conditional RF | 26.83 | 25.63 | 0.7963 | 26.00 | 0.8000 |
| Conditional RF, family | 26.00 | 25.33 | 0.7835 | 26.00 | 0.8000 |
| Conditional logistic | 27.00 | 25.67 | 0.8148 | 24.00 | 0.7556 |
| Conditional logistic, family | 27.00 | 25.42 | 0.8019 | 25.00 | 0.7778 |
| Time-pair RF | 26.50 | 25.42 | 0.7747 | 25.50 | 0.7667 |

Each original and LOFO value averages six forest seeds. The alternate values average 12 partitions × six seeds. Logistic repeats identical predictions within each partition. The large advantage of difference RF on the original fold pattern reverses here. Conditional RF is slightly ahead of GO on the alternate partitions and ties exactly in LOFO. Conditional logistic is slightly ahead on the alternate partitions but trails LOFO by two cases. This supplies a direct falsification of a robust benefit for the difference RF and weakens the conditional logistic result. The alternate partitions reuse all 28 exclusive cases. They test partition sensitivity without giving independent evidence of predictive generalization. No difference in fallback proof coverage is measured.

## Reproduction

Python 3.13.9, NumPy 1.26.4 and scikit-learn 1.7.2.

```sh
python3 -B experiments/OrbitFeaturePartitions.py --workers 4 | cmp results/orbit-feature-partitions.json -
```

The [script](../experiments/OrbitFeaturePartitions.py) shares fitting and scoring logic with the preceding diagnostic. The [report](../results/orbit-feature-partitions.json) includes each partition and forest seed's first hits, family accuracy, saved CPU time excluding policy cost, and case-level gains and losses relative to GO. Review remains pending.
