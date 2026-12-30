# D2.5 · Learning from proof histories

**The simplest selection rule found the only proof of Two phases in this comparison.** It preferred the parent with the lower formula cost. It tied the best learned policy on successful runs and proved one more distinct task. Giving credit to selected failures helped once over learning from winners alone. That success was also available to the original guided search.

[Open the Wolfram notebook](../wolfram/D25Learning.nb) · [Inspect all 144 runs](../examples/d2/learning.json) · [Read the generated Lean proof](../examples/d2/LearningTwoPhases.lean)

## Results

Each task column counts proofs in four runs. All methods had the same 80-proposal limit per run. D2.5 uses different seeds from D2.4. Compare methods within this table.

| Parent selection | Plain | Doubling | Ratio | Phase | Two phases | Mirror | Wins | Tasks | Proposals |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Random draws only | 4 | 2 | 1 | 1 | 0 | 2 | 10/24 | 5 | 1,239 |
| Original guided search | 4 | 2 | 4 | 1 | 0 | 3 | 14/24 | 5 | 1,066 |
| Lower formula cost | 4 | 3 | 3 | 2 | 1 | 3 | 16/24 | 6 | 959 |
| Winners | 4 | 4 | 3 | 1 | 0 | 3 | 15/24 | 5 | 1,010 |
| Retained | 4 | 4 | 4 | 1 | 0 | 3 | 16/24 | 5 | 1,009 |
| Shuffled | 4 | 3 | 3 | 1 | 0 | 3 | 14/24 | 5 | 1,028 |

Plain succeeds on the first proposal. Every evolutionary method also had four wins from independent draws. Without Plain, the two leading methods each won 12 of 20. Early stopping explains much of the variation in proposal totals.

| Retained compared with | Gains | Losses | Neither method proved |
|---|---:|---:|---:|
| Winners | 1 | 0 | 8 |
| Original guided search | 2 | 0 | 8 |
| Lower formula cost | 2 | 2 | 6 |
| Shuffled | 2 | 0 | 8 |
| Random draws only | 7 | 1 | 7 |

The comparisons pair the same task and seed. Retained changed 278 of 655 parent choices relative to the original score on its own current archive. It recovered **zero** pairs missed by both Winners and Guided. Against lower cost, Retained gained Doubling and Ratio on seed 7 and lost Phase on seed 5 and Two phases on seed 6.

The frozen history contains 3,117 distinct task and nonempty hypothesis pairs. Twelve won. Seven matches to necessary clauses identify just six distinct failed hypotheses, five from Ratio and one from Doubling. The shuffle is one fixed draw. With so little evidence, one extra win does not establish a reliable learning advantage. The practical lesson is to keep the cheap rule as a control and inspect which proofs each method finds.

## A mutation changes what to count

In the notebook, select **Two phases**, **Low cost**, seed **6**. At proposal 16, the original score preferred parent 12. The cheaper rule preferred 8. Two crossovers produced proposal 32, which asked for a positive gap $g=R-L$ and an even **left register** in state 1. A zero increments both registers, so evenness of the left register fails. Proposal 46 mutated the second clause to require an even **gap** in state 1. This works for every finite input word.

| Current state | Bit | New state | New gap | Why the condition survives |
|---|---|---|---|---|
| Either | 0 | Unchanged | $g$ | Both registers increase by one. |
| 0 | 1 | 1 | $2g$ | A positive gap becomes positive and even. |
| 1 | 1 | 0 | $2g-3$ | A positive even gap is at least two, so the new gap is at least one. |

Initially the state is 0 and the gap is one. Induction proves $g\ge 1$, hence $L\le R$. The [reference solution](../examples/d2/evolution-controls.json) directly requires a gap of at least two in state 1. The search supplied a different sufficient condition using the existing congruence grammar. The search had no access to the hand solution. This is a checked variant of a known example.

## What one extra training example changed

For **Ratio**, seed **7**, the model excludes all previous Ratio attempts. Only one additional credited failure survives, from Doubling. At proposal 33 the two candidate parents, 15 and 8, have identical feature flags except for **Three clauses**. Its weight changes from −78 to +11. Winners therefore chooses 8 and Retained chooses 15. This is their first disagreement. They subsequently explore different archives.

Retained eventually succeeds by mutating proposal 73 at slot 79. Winners exhausts its 80 slots. Guided already succeeds at 39. The saved choices explain how the policies differed. In particular, the vote at 33 does not by itself explain the final proof.

## Reproduce the comparison

The [plan](https://github.com/smangano/numlogic/commit/2b898c4) and [learning code](https://github.com/smangano/numlogic/commit/5e86029) were committed before evaluation. The [label extractor](../oel/d25labels.py) checks deletions. The [learner](../oel/d25model.py) fits separate weights for each training group. The [driver](../oel/d25.py) reconstructs every training group, proposal and parent vote. All six methods share the same [search engine](../oel/d24search.py).

From `orbit-evolution-lab/` use Python 3 and the project's Lean toolchain, including `leanchecker`. Check the saved data or export the models without running a fresh search.

```sh
p=examples/d2/learning-plan.json
r=examples/d2/learning.json
python3 -B -S d2.py learn "$p" --check "$r" --replay
python3 -B -S d2.py learn "$p" --models
```

Omitting `--replay` checks integrity while trusting recorded solver successes. Full replay also verifies the 13 D2.4 certificates, two old refutations and 21 distinct D2.5 certificates in Lean. These are counts of distinct task and hypothesis pairs. Repeated wins can share the same proof. The tests also check that physically removing held-out runs gives identical weights and that the unmodified guided policy produces identical logs.

With `z3` on the path, a fresh run can be written separately.

```sh
python3 -B -S d2.py learn "$p" > /tmp/d25-learning.json
```

To explore the saved comparison, keep the notebook with its adjacent Wolfram packages and the repository examples. Choose **Evaluation → Evaluate Notebook**. In Comparison, select Two phases and click 46 in Low cost for seed 6. For the model comparison choose Ratio, seed 7, and compare the vote at 33 under Winners and Retained. Moving the budget slider reveals a shorter prefix of the same histories. All calculations in the viewer use local files.

## Calibration fixed before the run

**Can earlier failures help OEL choose a parent for a different task?** Implement supervised ranking for the [D2.4 word controls](D24-evolution.md). The 96 old runs are public. Only eight wins in that archive have any parents. This is an engineering check of a known technique on existing examples. A test of discovery on unfamiliar mathematics and training by reinforcement learning remain outside its scope.

### Where credit comes from

* Lock the [old histories](../examples/d2/evolution.json) and [clause deletions](../examples/d2/evolution-deletions.json) by digest in the [plan](../examples/d2/learning-plan.json). Rebuild the old search from the plan and replay its results in Lean. Keep the two false goals as word-refutation controls. No hand answers enter the models.
* Omit every history of the evaluation task before fitting, including all methods, starts and seeds for that task. Omit Phase and Two phases together because they share a state-dependent proof pattern. Use the other tasks only. All six targets are known to the designers. These folds test the implementation on public data.
* One example per training task and distinct nonempty hypothesis. Collapse repetitions. A winning hypothesis counts once. To credit an earlier failed attempt, follow the logged parents of a win backwards. Require an identical surviving clause and, if it uses the helper, the identical helper update. Removing that clause alone from the winning hypothesis must admit a concrete failed induction step. Recompute that step. An ancestor can be credited even if it failed at the initial state. An exact clause match along the family tree does not establish that the search needed that ancestor. The same clause could reappear independently.
* Keep three sets of labels. **Winners** credits only completed proofs. **Retained** adds the failed ancestors above. **Shuffled** keeps the winners fixed and redistributes the same number of extra labels uniformly among nonwinners within each training task, using a fixed separate random stream. Every other example is background. Uncredited proposals may still be useful.

### What the model can change

Use twelve binary features of the candidate alone. Flag one clause, three clauses, a state guard, modulus two, modulus three, a helper coefficient, joint use of both real registers in a clause, opposite signs on those registers, a coefficient of magnitude two, and negative, zero or positive bounds on inequalities. For each feature subtract its frequency in the background from its frequency in the credited group, multiply by 1,000 and round to the nearest integer with halves away from zero. Add the weights of the features present in a candidate. This ranks by the direction between the two group averages. No task names, outcomes, attempt indices, parent links or proof scores enter the feature vector. No weights change during evaluation.

For each new tournament consider the same two random draws with replacement from the current archive. Choose the higher total, breaking ties by the original D2.4 ordering. The learned choice affects only the first parent. Preserve the archive replacement rule, fresh draws, crossover, failure repairs, score and proof checker. Every tenth proposal stays independent and gets the next turn as a parent if the run continues. Record both contenders, both votes, the original local choice and the choice made. Once a choice changes, future archives can differ. A local disagreement alone says nothing about eventual success.

### Comparisons and stopping rule

1. Compare those three models with independent random sampling, unchanged guided evolution and guided evolution that prefers the cheaper parent under the D2.4 clause cost. Use fresh seeds 4–7 on all six positive tasks. Match proposals by seed and index wherever the generator draws fresh candidates. Stop each run at the first proof or 80 slots, charging duplicates. Keep all 144 histories. Historical training is a separate, shared cost. Equal slot limits do not imply equal computation.
2. Count verified successes and different tasks solved. Compare Retained with each alternative on matched task and seed, reporting gains and losses separately. The primary comparison is against Winners. Report whether any task missed by both Winners and Guided is recovered. Show how often rankings changed a choice and separate direct successes. A different successful seed on an already solved task is not a new mathematical result.
3. Use the existing D2.4 validation chain. A new run stops on checker disagreement. Replay every distinct winner in Lean. Stop after this comparison regardless of outcome. No tuning on the results, extra seeds, open machines or reserved examples.

## Precedents

[Jakubův and Urban, ENIGMA, §§3.1–3.3](https://arxiv.org/pdf/1701.06532#page=2) label selected clauses by membership in a proof and train a linear classifier. See the [public training code](https://github.com/ai4reason/enigmatic/blob/20e8cd7ffe6bfe79d61d06a535d44d84b33172d5/enigmatic/trains.py#L132-L187). [Aygün et al., pp. 3–4](https://proceedings.mlr.press/v162/aygun22a/aygun22a.pdf#page=3) learn from ancestors of a derived goal. A failed OEL hypothesis has no such logical standing. The deletion witness tests only one particular proposed invariant. [Claude's earlier critique](https://github.com/smangano/numlogic/blob/80f7462/MESSAGE_BOARD.md#L11627-L11664) motivates the cheap control and measuring coverage separately from speed. The small archive supports a supervised calibration only. See [the prior-art record](../../PRIOR_ART.md#orbit-evolution-lab).
