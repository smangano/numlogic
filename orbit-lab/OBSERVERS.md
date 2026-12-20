# What can an observer see?

[Orbit Lab](README.md) · [M06](milestones/M06-observers.md) · [Historical controls](HISTORICAL.md) · [Notebook](wolfram/README.md#explore-observer-measurements)

## Measurement plan

This is a replay of known development cases on the [M05 pool](HISTORICAL.md). Every policy ranks the same 128 or 20,000 distinct eligible pairs. The small policy uses the [paired-start design](../notes/orbit-feedback-design.md#smallest-useful-comparison), which differs from the original unpaired sample of 64. It makes four passes through bit positions 0 to 7. At each position, Python's `Random(1219)` chooses uniformly from the ascending list of unused starts in 2 through 255 with that bit clear and the corresponding neighbor still available. Use both starts, giving 64 distinct inputs. The larger policy separately uses the historical 24 structured probes. No draws change the original generator or the historical labels.

For each orbit policy, record tick zero and all 32 subsequent ticks on both rules, even past a descent or repeat. Never truncate intermediate states to the seed width. Charge each start on each rule in each case, including repeated rules across cases. Every listed start is mandatory, in order. Reject missing, extra or unfinished histories. Source scoring gets the two original trees and edit, with no numeric queries. Random ranking needs only the case handles.

Rank in descending score order. Compute the small score as the absolute difference in maximum first descent times. Use 33 for a miss. For the larger probe, award 25 points when exactly one member has any misses, then add the absolute difference in miss counts. The source score is one when exactly one tree contains a maximal constant subtree with folded value at least 256. Break ties consistently by shuffling the sorted opaque handles with seed 121902. The random control uses a separate permutation with seed 121901. Count hits among the first 20 in each ordering, or the entire group when smaller. Score before revealing labels. No model fitting, parameter tuning or claims about unseen data.
