# Does removing redundant feature orders help proof selection?

Removing duplicate feature orders did not improve the evolved forest's decisions. A stricter correlation filter sometimes reversed an earlier mistake and still lost correct first choices. Both filtered versions of evolution had fewer correct first choices than the original G and O forest on average. Evolution also trailed its matched random search.

This is a continuation of the [first feature pilot](orbit-feature-pilot.md). It uses the same frozen input of 343 development scanners in 139 families, of which 28 scanners in 15 families distinguish the two proof methods. One scanner accepts both methods and 314 accept neither. The 990 reserved scanners stayed out of the experiment.

## Filtering

Keep the five outer family folds, five inner family folds, forest hyperparameters, five search seeds and six final forest seeds from the first pilot. All candidate rankings and filters use only the outer training rows. The inner residuals are estimated with the original forest seed and held fixed when changing just the final forest seed. Compare the following two procedures, each with the matched random and evolutionary searches.

- **Exact order filtering.** Reject a constant formula or one whose ordering of the training rows (including ties) matches an original G or O column or an earlier accepted candidate, in either direction. Retain the first formula found for each order. Only retained candidates can become parents. Rank candidates by the same error correlation as in the pilot and add the three highest-ranked orders.
- **Correlation pruning.** Use the exact same retained candidate pools as above. Starting from the highest-scoring formula, skip a candidate if its absolute Spearman correlation exceeds 0.95 with any nonconstant original feature or already selected formula. Compute ranks with average ranks for tied values. Keep up to three formulas. The 0.95 threshold was fixed before evaluating any outer-fold predictions.

Both search methods have four rounds of 16 proposals, including rejected candidates. They share the first 16 proposals for each fold and search seed. If fewer than two eligible parents exist at the start of a round, evolution draws fresh formulas for that round. The second procedure uses the already evaluated candidates and spends no extra formula proposals. All fold/search combinations supplied three formulas in both procedures.

This diagnostic applies the rank redundancy idea already discussed in the [prior pilot](orbit-feature-pilot.md#how-to-reproduce-it). [gplearn 0.4.3](https://gplearn.readthedocs.io/en/stable/_modules/gplearn/genetic.html) includes rank-based correlation pruning. [Virgolin et al., Algorithm 1 and §5](https://arxiv.org/pdf/1907.02260#page=5) compare feature evolution and random search, using refits to score candidates. There is no new method claim here. Independent review of this follow-up is deferred.

## Results

| Features | First hits with forest seed 10017, five searches | Mean squared probability error, seed 10017 |
|---|---|---:|
| G and O | 27 | 0.01753 |
| Pilot random | 25, 25, 24, 24, 24 | 0.01977 |
| Pilot evolved | 24, 24, 24, 24, 24 | 0.01985 |
| Exact order, random | 25, 26, 24, 24, 24 | 0.01959 |
| Exact order, evolved | 24, 24, 24, 24, 24 | 0.01988 |
| Correlation pruning, random | 24, 25, 25, 25, 24 | 0.01927 |
| Correlation pruning, evolved | 26, 24, 24, 24, 25 | 0.01918 |

First hits count the cases where the first selected method produced a Lean-checked proof in the saved M10 run. Subtract one from each count to get the hits among the 28 exclusive cases. Probability error is the Brier score averaged over both proof methods.

The exact order filter raised evolution's distinct new training orders from 39 to 75 out of 75 slots. For random search, the increase was from 67 to 75. Out of 1,600 attempted formulas per search method over all folds and seeds, random search retained 1,483 (18 constant, 85 original-order matches, 14 repetitions). Evolution retained 1,238 (22 constant, 70 original-order matches, 270 repetitions). Each rejection spends one proposal. Exact order uniqueness is local to each fold and search. Correlation pruning also filled all 75 slots for each method.

With the original forest seed, the exact filter leaves evolution missing the same five scanners in every run (1674, 14036, 14246, 21164, 39633). With correlation pruning, evolution corrects the GO error on 39633 in search seeds 0 and 4. In seed 0 it loses two previously correct choices, 14036 and 14246. In seed 4 it loses three, 1674, 14036 and 14246. Neither run surpasses GO's 27 first hits.

### Sensitivity to the final forest seed

| Features | Mean first hits | Mean accuracy across exclusive families | Mean Brier score | Fixes vs GO | Regressions vs GO |
|---|---:|---:|---:|---:|---:|
| G and O | 26.33 | 0.8370 | 0.01873 | — | — |
| Pilot random | 26.10 | 0.8274 | 0.01865 | 17 | 24 |
| Pilot evolved | 25.67 | 0.8015 | 0.01870 | 13 | 33 |
| Exact order, random | 26.07 | 0.8237 | 0.01858 | 16 | 24 |
| Exact order, evolved | 25.67 | 0.8015 | 0.01880 | 13 | 33 |
| Correlation pruning, random | 26.03 | 0.8274 | 0.01871 | 14 | 23 |
| Correlation pruning, evolved | 25.50 | 0.8037 | 0.01889 | 12 | 37 |

Each augmented row averages 30 runs (five search seeds times six final forest seeds). GO averages six runs. Fixes and regressions are case counts summed across the 30 comparisons to the same-seed GO baseline. The family measure gives each exclusive family equal weight. These are descriptive results on repeatedly used development cases. They are sensitive to the small number of exclusive cases and do not measure speed or new proofs.

| Evolution vs matched random search | Wins | Ties | Losses |
|---|---:|---:|---:|
| Pilot | 2 | 15 | 13 |
| Exact order | 3 | 15 | 12 |
| Correlation pruning | 4 | 12 | 14 |

Relative to GO, the exact order version of evolution beats the baseline 8 times, ties 7 and loses 15. Correlation pruning beats it 6 times, ties 9 and loses 15. Exact order filtering retains all 13 evolved fixes and all 33 regressions from the pilot in the corresponding runs. Correlation pruning retains 9 prior fixes, loses 4 and introduces 3 more. It also removes 7 prior regressions and introduces 11 more. For random search, the exact filter retains 15 prior fixes, loses 2 and adds 1. Correlation pruning retains 12, loses 5 and adds 2.

The filters increased the number of distinct complete training orders available to the trees. Proof selection did not improve. This limited comparison gives no reason to extend the residual-driven search on the reserved cases. The diagnostic stops here.

## Reproduction

Run from the repository root with Python 3.13.9, NumPy 1.26.4, SciPy 1.16.3 and scikit-learn 1.7.2.

```sh
python3 -B experiments/OrbitFeatureNovelty.py | cmp results/orbit-feature-novelty.json -
```

Optional `--workers 4` distributes the outer folds among local processes. The parallel and serial runs produced byte-identical reports.

The [script](../experiments/OrbitFeatureNovelty.py) reads only the frozen development [CSV](../results/orbit-feature-input.csv). It regenerates the old GO and pilot scores and formulas, asserting that they match the [archived report](../results/orbit-feature-pilot.json), including the final forest seed sensitivity counts. The [follow-up report](../results/orbit-feature-novelty.json) records every fitted formula, rejected proposal count, training-order count, score, and case-level fix and regression for each forest seed.
