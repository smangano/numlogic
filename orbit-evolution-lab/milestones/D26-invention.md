# D2.6 · Can a machine learn what to measure?

**OEL learned a useful rule that transferred to new tables. A simple calculation on the table matched its proof coverage.** The learned method found 99 short proofs and the direct method found 100. Every inequality needed to prove the missing case was already available to the learner. Stop at this calibration.

[Notebook](../wolfram/D26Invention.nb) · [Protocol frozen before B](https://github.com/smangano/numlogic/blob/64d1e52/orbit-evolution-lab/milestones/D26-protocol.md) · [Training](../examples/d2/d26-train.json) · [Held-out results](../examples/d2/d26-test.json) · [Worked Lean proofs](../examples/d2/D26Examples.lean)

## Why change the vocabulary?

Each table reads a word of zeros and ones. On each bit it updates an internal state and two integer registers L and R. The goal is to prove that **L never exceeds R**, no matter how long the word is. To use induction, a prover may need a second fact that stays true and rules out dangerous states.

In [D2.5c](D25c-houdini.md), using a fixed list of conditions and dropping the ones that failed already sufficed for 360 out of 360 proofs. Here **every one of the 200 new tables has an obstruction** to that strategy, even allowing every condition on the list at once and any one of the old helper updates. For each update we exhibit a point the old conditions cannot distinguish from safe examples in the needed direction. A bit or two from that point breaks the goal. The [protocol](D26-protocol.md#what-the-witnesses-rule-out) explains why this rules out a proof in that language. Python and Wolfram check this finite argument. Lean checks the positive proofs.

## What did OEL learn?

OEL evaluated 325 ways to combine the coefficients in the table and the two original register projections. It chose six rules from 100 training tables. Each rule proposes an inequality whose bound comes from the values observed on words up to length four. Training used a sufficient test of induction for one inequality at a time. This gave 96 training hits. The learner received no planted inequalities.

The first four rules all ask the same question. **What determines the next gap between the two registers?** If a row gives L′ and R′, subtract the coefficients in L′ from those in R′. Remove any common factor. Try a lower bound on that linear combination. OEL selected the rows in order 10, 01, 00, 11, where the first bit is the current state and the second is the input. These four rules added 47, 29, 13 and 3 training hits. Rules five and six added two each.

For example, on **B001**, row 10 gives coefficients (2,0) and (1,−2). Subtracting gives (−1,−2). The observed minimum of −L−2R is −6. The resulting extra condition is

$$L+2R \le 6.$$

At the hypothetical point with state 1, L = −3 and R = 6, the goal holds but the left side is 9. The condition excludes this point. Reading zero there would give L′ = −9 and R′ = −12, breaking the goal. Lean proves the new inequality works for every finite word from the real start. Try **Library**, **Base failure** and **Proof** on B001 in the notebook.

## Seven methods on the same 100 test tables

The [frozen experiment](D26-protocol.md) uses distinct table families and planted directions across the two panels. Every method adds four inequalities to the 528 visible conditions. All have a cap of 32 preservation questions per table. The prover first checks whether an inductive set survives, then tries to extract a proof with at most three supporting conditions. **Closed** includes large sets accepted by Z3. **Proved** requires the short proof in Lean. The final columns compare the learner with each control on the same cases.

| Method | Closed | Proved | Inconclusive | Questions | Learned alone | Control alone |
|---|---:|---:|---:|---:|---:|---:|
| Learned rules | 100 | 99 | 1 | 395 | — | — |
| Uniform random additions | 10 | 9 | 1 | 81 | 91 | 1 |
| Size order | 3 | 3 | 0 | 12 | 96 | 0 |
| Random directions with fitted bounds | 40 | 39 | 1 | 210 | 61 | 1 |
| Size order with fitted bounds | 41 | 37 | 4 | 331 | 62 | 0 |
| Wider bounds on old directions | 36 | 33 | 3 | 297 | 66 | 0 |
| Direct gap directions plus fallback | 100 | 100 | 0 | 389 | 0 | 1 |

All ten inconclusive runs closed a set and reached the limit during reduction. Early exclusions often needed no solver. The ledger reports both logical questions and fresh-run solver process counts. A SAT answer costs a second invocation to extract a witness. Each random comparison is a single seeded draw per table. The original ten-proof margin over random and size order passed. The stronger margin over **every** control failed.

## What accounts for the result?

The following audit reads the saved proof clauses and additions. It does not change any score. Reproduce it in [test_d26.py](../tests/test_d26.py).

- **The generator leaves a clue.** In 99 tables, one of the four next-gap directions matches the planted direction. Only 58 get the exact planted inequality as a direct offer, since the bound is fitted separately. B064 is the sole exception for direction. Both methods prove it with help from the fallback.
- **The learner recovered the direct rule.** Running only its first four rules gives the same four additions as the direct policy, up to order, including the common size-ordered fallback. With all six rules the sets of four additions still agree on 74 tables. Seven of the 100 direct proofs use a fallback condition. Crediting all 100 to gap directions alone would overstate the result.
- **B007 separates having a proof from finding it.** Both methods can express the proof using $-L-2R\ge6$ and $R-L\ge1$. The learned method used up its 32 questions trying to shorten the closed set. The direct method finished in 23. Its proof is [D24Trial0](../examples/d2/D26Examples.lean). All 100 tables therefore have short Lean-checked proofs expressible in the learner's vocabulary, with 99 found in budget.
- **B036 distinguishes two ways to prove the same thing.** Rule five adds the L projection to the coefficients (−4,−1) of the last R update. It gives $3L+R\le4$. The direct policy uses a fallback giving $2L+R\le3$. Neither condition was among the other method's offers. Compare [D24Trial1 and D24Trial2](../examples/d2/D26Examples.lean). Rule five also occurs in the B069 proof, where the control supplied the same condition by fallback. Rule six occurs in no learned winner.

**Decision.** Keep measurement generation separate from conjunction search. This benchmark shows that a learner can recover a transferable computation. Its construction makes the clue common, so it gives little evidence about discovery when the relevant measurement is hidden. The protocol stops here. We did not run a scanner trial or retune after seeing B.

## Prior work and scope

[Dijkstra, EWD472 §3, Example 2](https://www.cs.utexas.edu/~EWD/transcriptions/EWD04xx/EWD472.html) gives the assignment substitution rule. Applying it to the goal gives the next-gap expression directly. Our direct control uses its direction and fits a bound from prefixes. [Padhi, Sharma and Millstein, §§2–3](https://web.cs.ucla.edu/~todd/research/pldi16.pdf#page=6) and the [PIE implementation](https://github.com/SaswatPadhi/LoopInvGen/blob/6ac90265b11431c9477dfbd33e3e3380234c0499/src/PIE.ml#L38-L78) synthesize features for conflicts within a task. [Betts et al., §4.3, Table 3](https://pdeligia.github.io/lib/papers/invariants_tse18.pdf#page=9) assess candidate rules in GPUVerify by turning them off and testing verification, including timeouts. See the [generator implementation](https://github.com/mc-imperial/gpuverify/blob/49219770aad01231edd0d8e0fa3ed036006cf32a/GPUVerifyVCGen/InvariantGenerationRules/PowerOfTwoInvariantGenerator.cs#L23-L77). [Si et al., Code2Inv §5.3](https://www.cis.upenn.edu/~mhnaik/papers/neurips18.pdf#page=8) transfer an invariant policy and continue learning on test programs. D2.6 freezes the rules, certifies the base obstruction and measures the additional short proofs on the same tables. These are experimental choices. We claim no new principle of program verification.

## Reproduce from orbit-evolution-lab

Use the repository's pinned Lean toolchain and Z3 on PATH. The recorded run used Python 3.15.2, Z3 4.15.4 and Lean 4.29.0. Different SAT witnesses can affect the cost of a fresh search under a cap. The following commands instead validate the recorded witnesses against the actual steps and independently repeat the negative solver answers.

```sh
python3 -B -S d2.py invent-train --check examples/d2/d26-train.json --replay --workers 4
python3 -B -S d2.py invent-test examples/d2/d26-train.json --check examples/d2/d26-test.json --z3 --replay --workers 4
python3 -B -S -m unittest discover -s tests -p 'test_d26*.py' -v
WolframKernel -noinit -noprompt -script wolfram/D26InventionTest.wls
```

With both replay commands, Lean checks the 200 supplied proofs and 320 successful method submissions, including repeated proofs across methods. Each generated proof undergoes kernel replay and an axiom audit. Plain `--check` reconstructs the records trusting stored UNSAT answers. Add `--z3` on the comparison for independent solver checks and `--replay` on both commands for Lean. For a fresh run redirect `invent-train --workers 4` to a new JSON file and pass it to `invent-test` without `--check`. Both fresh commands require Lean.
