# Twenty-minute Orbit Lab feature and proof-choice search · 21 December 2026

This is the independently iterated development pilot starting at `1bfb634` on `codex/orbit-feature-pilot`. The wall-clock allocation was 02:40:33–03:00:33 UTC. It continues the [original formula search](orbit-feature-pilot.md) and [rank-redundancy diagnostic](orbit-feature-novelty.md) at Sal's request. Each experiment has a runnable script, saved outputs, and a short explanation of method, comparison and limits. All experiments read the same 343-row development snapshot. No new proof searches were made or reserved scanner outcomes accessed. Independent review has been deferred.

## Linked experiments

| Experiment | Development result |
|---|---|
| [1. Direct choice objectives](orbit-feature-objective.md) | Difference RF 27.00 first hits vs GO 26.33. Conditional RF 26.83, deterministic conditional logistic 27. |
| [2. Nested wrapper fitness](orbit-feature-wrapper.md) | Conditional logistic random search tied raw logistic at 27 across every search. Evolved search averaged 26.8. |
| [3. Partition stress](orbit-feature-partitions.md) | Difference RF collapses to 22.01 on 12 alternate partitions (GO 25.11). Conditional RF has a small mean advantage (25.63) and ties GO at 26 in leave-one-family-out. Conditional logistic underperforms GO in leave-one-family-out. |
| [4. Operand scaling](orbit-feature-scaling.md) | Standardization raises evolved forest mean from 25.67 to 26.13 and narrows redundancy. It ties its random match and trails GO. |
| [5. Conditional residual objectives](orbit-feature-conditional.md) | Exclusive and family-weighted choice error do not help evolution. Conditional random forests are less sensitive to the formulas. |
| [6. Local nearest-neighbor selection](orbit-feature-neighbors.md) | Nested local selector trails GO across original, alternate and leave-one-family-out partitions. |
| [7–8. Structured and novelty-filtered searches](orbit-feature-structured.md) | Width-derived candidate features lose on the original partition. Standardized plus novelty-filtered evolved GO edges matched random by 0.083 hits across 12 alternate partitions but trails the raw conditional forest. |
| [9–10. Sparse selector and stress](orbit-feature-sparse.md) | A nested three-feature logistic subset underperforms on alternate partitions and wins by one first hit in leave-one-family-out. It frequently includes an old-top-flips circuit measurement. |
| [11–12. Width-block ablations and stress](orbit-feature-blocks.md) | Conditional logistic with the five old-top-flips columns alone attains 27 hits in the original, alternate mean and LOFO comparisons. A single width plus O hits 28 on the original folds but underperforms full GO logistic on alternate partitions. |

## Overall interpretation

Every model changes the first method of two fixed, independently checked searches. There are 13 C-only and 15 P-only cases, one both-success case, and 314 neither-success cases among 343 eligible scanners. The 28 exclusive cases belong to 15 families. An oracle can attain 29 first-choice hits, and even fixed ordering with the fallback already attains that full coverage. A first-choice hit improvement therefore changes the archived work avoided, with no extra proof coverage. The pilot's saved CPU measures omit feature and policy-evaluation costs.

The repeated five-fold partitions and leave-one-family-out runs stress sensitivity on these same development labels. Those repeats do not provide independent accuracy evidence. Many variants were investigated on the same development cases. The modest mean advantages and occasional one- or two-case gains should be treated as exploratory. The strongest recurring modeling signal is the old-top-flips G measurement. The five-width block alone returns 27 first hits in every partition comparison, against raw GO logistic 27 original, 25.67 alternate and 24 LOFO. O alone returns 24, 21.92 and 23. This observed feature association is consistent across the development partitions, with selection over many views and no independent validation. It cannot yet isolate the value of measuring more than one width. Evolved expressions offered no comparably stable benefit. This supplies a hypothesis for subsequent independently reviewed work if Sal wants to pursue it. It does not provide evidence for a general theorem or more proofs. The reserved set stays sealed pending review.
