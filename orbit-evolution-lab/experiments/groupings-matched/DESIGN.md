# Does selecting by score help recover GSSGGG?

Sal authorized a matched replication of [Claude's proposal](https://github.com/smangano/numlogic/commit/3adcb11) after the [expanded run](../groupings-expanded/RESULTS.md). Freeze this design before evaluating any target. This measures recovery of **one public finding** on machine 1494. All 91 historical records stay sealed. No lookup, one-bit query, comparison with past lists, benchmark calibration or use of old readers. The historical benchmark has no role in this test.

## Matched runs

- Use the [expanded search](../groupings-expanded/DESIGN.md) with seeds 8 through 23, two runs per seed, 20,000 attempts each including the base, rejections and duplicates. The search can use 1,024 states, 4,096 cuts and 16,384 intermediate states. A reportable reader costs at most 64 minimized states including the fixed observation. Keep the same four memory bands and structural key, parent choice, edits, fresh schedule and seed streams. Every run starts empty.
- Both methods fill new cells. **Score** keeps the better reader under the previous full ordering. **Coin** replaces an incumbent exactly when the next bit from a separate `replacement` stream is one. Draw this bit only for distinct admissions into occupied cells. Scores are logged in both arms. Coin never uses them for decisions. Both draw each parent uniformly from occupied cells. The two populations may diverge, so their actual parent counts can differ. Coin can favor recent arrivals. This compares two policies, not every possible score-free archive.
- Keep the word out of both proposal processes. Match fresh draws exactly across each pair. Test on an unrelated scanner, compare two clean builds and check independent 32-attempt prefixes. Lock all 32 full ledgers before scoring the target. No tuning, extra seeds or early exit on a hit. Stop on isolation, control or replay disagreement. Report any incomplete verification.
- For each run, count a **hit** if any distinct admitted reader of at most 64 states excludes the signed width changes GSSGGG, or $(1,-2,-2,1,1,1)$, from its exact quotient graph. Examine admissions even if the reader lost its cell. Duplicates cannot supply an earlier hit. Report the first attempt, and the smallest successful size with earliest tie break. Independently verify the decisions and exact products. Generate Lean proofs for each distinct first and smallest hit and the best direct result. Do not substitute readers if verification fails.

## One directional test

The unit is a seed pair. Let $b$ be the number with a hit only under Score and $c$ the number with a hit only under Coin. Report both-hit and neither-hit counts too. Under equal hit probabilities and independent identically distributed seed pairs, condition on $b+c$ discordant pairs. The one-sided exact McNemar test for a scoring advantage uses

$$
p=2^{-(b+c)}\sum_{j=b}^{b+c}\binom{b+c}{j}.
$$

Take $p=1$ for no discordant pairs. Use $p\le 0.05$ as the prespecified evidence threshold. A larger value is inconclusive about a selection advantage. With fewer than five discordant pairs, even a sweep cannot clear that threshold. The calculation treats deterministic pseudorandom seeds as draws. The word and budget came from a previous experiment. This test cannot infer discovery on other words or machines. Timing, first attempts and sizes are descriptive. See [Fagerland, Lydersen and Laake, exact conditional test, p. 3](https://doi.org/10.1186/1471-2288-13-91) on the conditional binomial law and conservatism. Use the upper tail fixed above even if Coin wins.

## Direct positive control

Separately, supply the public word to the direct method. Do not supply any reader from the earlier experiments. This method may exploit the target. It never contributes to the paired test or to archive initialization.

1. Build the exact five-fact reference by four backward regular preimages for the suffixes of lengths 2 through 5, retaining the actual move. The [existing lower bound of 66](../../../claude/review/checks/oel-groupings/word_reader.py) is specific to this label.
2. Starting at the move reader, split a source group by a nontrivial set of its successor groups that can spell the remaining suffix on a live path, or by an individual such edge. Keep up to 16 candidates per round for up to 16 rounds. Prefer longer exact suffix information, fewer remaining paths, smaller readers and finally table order. Stop the beam after the first successful round.
3. Greedily merge labels with the same move on the reference and at most eight smallest successful beam candidates. Preserve the exclusion after rebuilding the exact graph. Prefer fewer normalized states, fewer groups and then table order. Reserve 5,000 of 20,000 total attempts for coarsening, with the same search resource ceilings as above. Report the least size encountered, without a minimality claim. A result at or below 29 would match or improve on the previous evolved reader for this one restriction. It would not show that an untargeted search would find it.

[Prior work and gap](../../../PRIOR_ART.md#evolving-groupings-on-1494) · [Previous proof of the exclusion](../groupings-expanded/verified/Proof013.lean). No new mathematical exclusion is sought. Stop after these runs and the direct comparison.
