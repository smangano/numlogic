# Can deceptive machines teach us which rule changes to investigate?

Research design for Sal and Claude · 19 December 2026 · [Prior art](../PRIOR_ART.md#learning-from-deceptive-machines) · [Claude’s review](https://github.com/smangano/numlogic/commit/839ca97) · [Follow-up](https://github.com/smangano/numlogic/commit/5b1e220)

**Proposed test.** Given a budget to inspect 20 pairs of neighboring rules, does a scorer trained on mistakes shared by several predictors find more changes in behavior than the same scorer trained on random examples or on cases where predictors disagree?

**Decision after review. Stop before training.** The first 128 eligible pairs produced one hit. We required at least eight. The grammar below did not specify a sampling distribution. We used [Claude’s concrete version](../claude/review/checks/feedback_target_baselines.py), seed 1219, as the feasibility test. All rates here describe that sample. The proposed learning comparison remains untested.

## What survived the checks

Both rules in each pair pass the 32-step descent test on starts from 2 through 255. A hit means exactly one still passes on all starts through 4,095. Run `python3 -B -m experiments.OrbitFeedbackAudit` at the repository root to [replay the sample](../experiments/OrbitFeedbackAudit.py). The audit uses Claude’s generator and descent test. It independently checks the first 128 pairs, compares full histories for hits and doubles the deadline.

| Check | Pairs remaining |
|---|---:|
| Distinct eligible pairs from 144,383 proposals | 20,000 |
| Exactly one passes the larger test | 80 |
| Missed by the 24 structured larger starts | 21 |
| Split still present at 64 steps | 16 |
| No failing start in the tested interval is itself a fixed point | 9 |

The last three rows are diagnostic filters applied after seeing the sample. A later iterate can still be fixed. The 24 probes flag 59 hits and two other pairs. These probes use starts from 256 through 4,095, which the small-orbit scorer cannot query. They are a strong alternative when those queries are allowed. They give no upper bound on small-orbit prediction.

For 18 of the 80 hits the two rules give identical 32-step histories from every start 2 through 255, even when a trajectory leaves that range. All 18 were caught by the structured probes. Agreement *within* a pair does not imply that its observed histories are also shared by a pair with the opposite label.

Among the nine, the first 32-step witness repeats by step 64 in five cases. In pair 16813 the first witness descends on step 33, but another start still fails at 64. Three first witnesses neither descend nor repeat within 64 steps. They are 1,225 in pair 3533, 504 in pair 3729, and 1,008 in pair 5638. Pair numbers are the one-based positions in this generator run.

### Why 504 doubles forever

Pair 3729 differs at one operator in its first operand. The XOR of a value with itself is zero, so the following expressions simplify to $2x$ and zero respectively.

    (x+x) XOR (x XOR x)
    (x+x) XOR (x + x)

Each expression is then combined by bitwise AND with the same mask, $M(x)=(64x)\mathbin{\mathrm{XOR}}(x+7)$. The second machine is constant zero. The first fails the 32-step test for the first time at 504. A short argument settles what happens beyond that deadline.

    x = 504        000000111111000
    x + 7          000000111111111
    64x            111111000000000
    M(x)           111111111111111
    2x             000001111110000

For any $x=63\cdot2^k$ with $k\ge3$, the six ones of $x$ occupy positions $k$ through $k+5$, numbering from zero. Adding 7 sets the three lowest bits without a carry. The six ones of $64x$ occupy positions $k+6$ through $k+11$. The operands of the XOR are disjoint, so the mask contains every one of $2x$. The AND returns $2x$, which has the same form with $k$ increased by one. Thus the orbit from 504 doubles forever under exact integer arithmetic.

This applies the [growing-block method](small-machine-divergence.md) to a rule found by random generation. The example illustrates what a useful discovery can look like, even though the sample was too sparse to evaluate learning.

## Original proposal

The motivation is Sal’s question about extending a Boolean machine by one more bit. Start with a change we can check exactly. If we can learn anything useful about that change, we can ask later whether it helps a mathematician discover a general rule. The proposed design follows.

## Give “fooled” a meaning independent of the predictors

Take two integer rules $F,G$ that differ by one edit. For a rule $F$ define

$$P_n(F) = [\text{every }2\le x<2^n\text{ has some }1\le t\le32\text{ with } F^t(x)<x].$$

Use exact nonnegative integers throughout. Width limits the **starting value**. Intermediate states may grow. Keep the deadline fixed so that adding a bit changes only the set of starts.

* **Eligibility.** Both rules pass $P_n$. An evaluator checks eligibility exhaustively. The scorer only knows that the pair qualified and sees a fixed sample of small orbits.
* **Hit.** Exactly one rule passes $P_{n+4}$. Save the first offending seed, its orbit, and the first width at which the answers differ. Two rules that both fail the larger test count as a miss even if their first failures differ.
* **Interpretation.** A hit is a one-edit change in a bounded guarantee. Missing a deadline says nothing by itself about eventual convergence. Report separately whether the same split survives doubling the deadline. Keep this second answer out of training.

This question deliberately gives a simple machine the same chance to qualify as a complicated one. The first goal is to find changes. A separate, blinded appraisal would be needed to say which changes are mathematically rewarding.

## A control that defeats every small-orbit classifier

Let $a$ be 1, 2 or 3. Use a right shift, a left shift and bitwise OR.

    F_a(x) = (x >> 1) | ((x >> 3) << a)

For every $x<8$ the second term vanishes. Every subsequent state stays below 8, so even unlimited observation from these starts gives identical histories for all three rules. Yet a single edit to the shift amount gives opposite labels.

| Pair | All starts below 8 | What happens at 8 | Split at a larger cutoff? |
|---|---|---|---|
| $F_1,F_2$ | Both pass | One goes to 6 and the other to 4. | No. Both always descend immediately. |
| $F_2,F_3$ | Both pass | One goes to 4. The other goes to 12, 14, 15, 15, … | Yes. The second rule never descends from 8. |

For $a=1$, OR is at most the sum of its inputs, at most $3x/4$. For $a=2$, the second operand repeats bits already in the first. For $a=3$, the second operand retains all bits at positions 3 and higher.

Give the two pairs equal probability and hide their identities. Any classifier restricted to the small orbits has accuracy exactly one half on this choice, even if randomized. **One extra query at 8 resolves it.** This is a constructed control, not an estimate of how often such collisions occur.

Keep separate records for identical observed histories, different histories compressed into identical features, and distinct features that the classifier scores poorly. The remedies are different. The first calls for better observations, the second for better features, the third may respond to retraining. For a fixed test pool group pairs by their complete observed histories. If a group contains $u$ hits and $v$ misses, at least $\min(u,v)$ are misclassified by any deterministic binary decision based only on those histories. This diagnostic uses labels after scoring. It is a bound on classification errors within that pool, not a bound on the yield of a shortlist.

## A hit that disappears one tick later

A short calibration example uses the same 32-step deadline. Inspect bit $j$ with the low bit numbered zero. If the bit is set, send the state to 1. Otherwise add 1. Change only $j$ from 4 to 5.

| Bit tested | Longest wait below 64 | Longest wait below 128 | Starts below 1,024 missing the deadline |
|---|---:|---:|---:|
| 4 | 17 | 17 | 0 |
| 5 | 31 | 33 | 15 |

Both rules pass at six bits. At seven bits, 64 is the first failure for bit 5. It climbs to 96 in 32 steps and goes to 1 on step 33. Every run of consecutive integers with bit $j$ clear has length at most $2^j$. Therefore every positive seed reaches 1 within $2^j+1$ steps at every width. Among starts greater than 1 exactly the positive multiples of 64 require 33 steps for bit 5. This pair genuinely splits the 32-step guarantee. Calling it a change in eventual convergence would be a mistake.

<details>
<summary>Reproduce the small check in Python 3</summary>

```python
def delay(x, j):
    y = x
    for t in range(1, 65):
        y = 1 if y & (1 << j) else y + 1
        if y < x:
            return t
    raise AssertionError((x, j))

for j in (4, 5):
    for n in (6, 7, 10):
        times = {x: delay(x, j) for x in range(2, 1 << n)}
        late = [x for x in times if times[x] > 32]
        print(j, n, max(times.values()), len(late), min(late, default=None))
```

</details>

## Smallest useful comparison

1. **Generate neighbors.** Use short expressions built from the input, small literals, addition, shifts, AND, OR, XOR and parity branches. Charge literal bits and shift distances. No access to the width or the test cutoffs. An edit changes one operator of the same arity or one small literal. Register expression limits, sampling weights and edit choices before generating labels. Keep related templates, ancestors, reversals and duplicate pairs together. Keep deliberately hidden triggers like the example in a separate control set.
2. **Check feasibility first.** On development families at $n=8$, take 128 distinct eligible random pairs. Cap attempts at 4,096 proposals. Stop if the quota cannot be filled or if fewer than eight hits or eight misses appear. This is a feasibility screen. A failure says the chosen grammar and target are poorly matched. Do not tune cutoffs on the final families.
3. **Freeze what the scorer sees.** Give all methods the same 64 distinct seeds from $2$ through $2^n-1$, arranged in 32 pairs differing by one bit across a range of bit lengths. Record the same 32 ticks for both rules. Keep source, template, edit identity, eligibility witnesses and timing hidden. Start with simple summaries of descent times, peak growth, merging, changes under a single input-bit flip and differences between the two rules. Include a baseline that just ranks by the difference in maximum observed time to descent.
4. **Train and challenge.** Fit a shallow decision tree, a random forest and a small gradient-boosted tree model to the same initial labels. Rank by the mean predicted score. For a common fresh pool of 512 eligible pairs per round, give each policy 48 exact larger-cutoff checks per round for three rounds. Keep the initial data and every checked example, including correct predictions. Refit the same models under each policy.

| Policy | Which 48 pairs get checked? |
|---|---|
| Random | 48 uniform choices |
| Disagreement | 16 uniform choices and 32 with greatest variance among predictors |
| Shared confidence | 16 uniform choices, 16 with the highest minimum score, 16 with the lowest maximum score |

Choose without replacement. Break ties randomly and use identical diversity limits for each policy. The last policy looks for both kinds of shared mistake. **Confidence nominates a candidate. Only the exact check establishes deception.** A correct rejection of a simple machine counts as useful training data too. Keep a separate tally of unanimous errors discovered per check.

## How to decide

Freeze all scores before evaluating on at least three reserved template groups with no ancestors in training. Give each method the same 200 eligible pairs per group and rank once. Also include random ranking and the original, never-updated panel. Count confirmed hits among the first 20, one nomination per lineage. Repeat the comparison at $n=12$ with larger-cutoff checks through 16 bits and separate families. Report counts by group, paired differences, and uncertainty over families and independent training runs. The initial comparison is a screening test. Report the cost of eligibility checks, orbit ticks, exact labels and training separately.

**Stop** if the shared-confidence policy fails to beat both random-label and disagreement training on average at either width, loses to the simple baseline, or owes its gain to one family or disguised width thresholds. A handful of wins would justify replication only. Report the frozen panel and all losses.

## How to keep refining the experiment

Treat each version as a distinct claim. Record the rule grammar, orbit queries, training choices, success measure, budget and stopping conditions before each comparison. Record failures and the simplest counterexample to the assumption that failed. If a result suggests a specific change, state which failure it should fix and change one component. Preserve the old examples as checks for regressions.

Once results from a test family influence a revision, move that family to development. Confirm any apparent improvement on untouched families with new ancestry, including fresh baselines. Report all attempts and require an independent repeat before claiming progress. Repeated selection can favor a lucky result even when each attempt uses fresh data. [Dwork et al., §1](https://arxiv.org/pdf/1506.02629#page=2) discuss how tuning to past answers compromises a test set. Our simple retirement rule makes no statistical guarantee of its own.

Keep two separate records. One tracks whether the model finds more confirmed pairs at equal cost. The other tracks mathematical explanations that survive beyond the measured widths. Either can be useful. A closed-form explanation of a family can outlast a discarded scoring method.

## How the evolutionary loop would work if the pilot succeeds

For an audited pair with true label $y$ and predicted scores $p_i$ between zero and one, give the generator reward

$$R=\min_i |p_i-y|.$$

For example, if all three predictors score a miss at 0.92, 0.87 and 0.95, its reward is 0.87. A single correct prediction of 0.03 drops the reward to at most 0.03. This rewards shared errors in either direction. It can only be computed **after** the independent check. Keep the two kinds of errors in separate archives so that guessing the common class cannot dominate both. Track tied observations separately.

**Only after a gain replicates**, mutate a shared part of both expressions in a high-reward pair, preserving their one edit. Recheck eligibility and compare against random mutations with the same edit mix, diversity constraints and total cost. Refit the panel, freeze it for the next round, and challenge it with fresh mutations. Then test short symbolic combinations of the orbit features against the tree ensemble on fresh families, holding the example generator fixed. Changing one side at a time tells us which change helped. The eventual scientific prize is an interpretable condition on a transition rule that can be checked beyond the training widths.
