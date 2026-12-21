# Does fitting each constructed feature improve its usefulness?

The original pilot scored formulas by their absolute correlation with estimated prediction error. A feature that explains error without helping a classifier might score highly. [Virgolin et al., §3.2 and Algorithm 1](https://arxiv.org/pdf/1907.02260#page=5) already propose scoring constructed features by refitting the learner on cross-validation training splits. This diagnostic applies a simplified version to the conditional logistic selector from the [objective comparison](orbit-feature-objective.md).

Reuse exactly the 343 development rows and five existing outer family folds. For each outer training set, use the same five inner family folds as the earlier residual calculation. A candidate adds one column to the original 38 G/O features. Fit the conditional logistic selector in every inner fold and score its out-of-fold C-choice probabilities on exclusive successes by family-balanced Brier error. Standardization is refitted only on the corresponding inner training exclusive rows. Each outer training fold draws 64 formula proposals per search, including redundant and constant attempts. Both searches share the initial 16 formulas and use the same four-term grammar and crossover/mutation as the original pilot. Skip exact repeated expressions and constants. Compare adding the best individual formula, adding the three individually best formulas and adding the three selected by the original residual objective. The three wrapper-selected features are scored individually and refitted jointly at the end. This does not replicate the paper's sequential feature construction algorithm. Five search seeds (100 × index + fold index) are fixed for both searches. Logistic fitting is deterministic.

| Selector | First hits across five search seeds | Mean first hits | Equal-family accuracy |
|---|---|---:|---:|
| Original GO (seed 10017) | 27 | 27.0 | 0.8667 |
| Raw conditional logistic | 27 | 27.0 | 0.8667 |
| Wrapper, random best one | 27, 27, 27, 27, 27 | 27.0 | 0.8667 |
| Wrapper, evolved best one | 27, 27, 27, 27, 26 | 26.8 | 0.8622 |
| Wrapper, random best three | 27, 27, 27, 27, 27 | 27.0 | 0.8667 |
| Wrapper, evolved best three | 27, 26, 27, 27, 27 | 26.8 | 0.8622 |
| Residual correlation, random three | 27, 27, 27, 27, 27 | 27.0 | 0.8667 |
| Residual correlation, evolved three | 27, 27, 27, 27, 27 | 27.0 | 0.8667 |

The more expensive direct fitness calculation did not raise first hits. Raw logistic and the random wrapper obtain the same saved fallback CPU as in the objective comparison (0.98995 s summed over 343 scanners, excluding policy cost). The best-one and best-three evolved wrappers average 0.98727 s. On the 28 exclusive cases in 15 families this is a weak negative result. The 990 reserved cases were never accessed. No new proofs or gains in coverage were obtained.

## Reproduction

Python 3.13.9, NumPy 1.26.4 and scikit-learn 1.7.2. The [script](../experiments/OrbitFeatureWrapper.py) reads the frozen development CSV and the [report](../results/orbit-feature-wrapper.json) includes every fitted formula, candidate fitness for selected wrapper features, and case-level fixes and regressions relative to GO.

```sh
python3 -B experiments/OrbitFeatureWrapper.py --workers 4 | cmp results/orbit-feature-wrapper.json -
```

Independent review is pending.
