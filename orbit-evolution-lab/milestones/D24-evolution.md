# D2.4 · Evolving induction hypotheses

**An unsuccessful proof contained half of a useful invariant.** On Ratio the guided search retained an evenness condition, then added a bound that was one unit too weak on its own. The two conditions together gave a proof. We can follow both through the saved history and check exactly what breaks when we remove either one.

[Explore the Wolfram notebook](../wolfram/D24Evolution.nb) · [Read the generated Lean](../examples/d2/EvolutionRatio.lean) · [Inspect the full log](../examples/d2/evolution.json)

## Results

We fixed the [plan and controls](https://github.com/smangano/numlogic/commit/c7b77c7) and [search implementation](https://github.com/smangano/numlogic/commit/91c57ef) before the run. Lean checked the eight hand answers separately. The search first found two genuine counterexamples. False start already fails on the empty word. Broken phase fails on `00`. Each cell below counts the seeds that produced a Lean-checked proof in at most 80 proposals, out of four.

| Task | Enumeration | Random | Evolution | Guided evolution |
|---|---:|---:|---:|---:|
| Plain | 4 | 4 | 4 | 4 |
| Doubling | 0 | 2 | 3 | 3 |
| Ratio | 0 | 0 | 1 | 3 |
| Phase | 0 | 1 | 0 | 0 |
| Two phases | 0 | 0 | 0 | 0 |
| Mirror | 4 | 1 | 0 | 2 |
| **Successful runs** | **8/24** | **8/24** | **8/24** | **12/24** |
| **Different tasks proved** | **2** | **4** | **3** | **4** |
| Proposals used | 1,364 | 1,466 | 1,413 | 1,242 |

Plain needs only the original claim. Removing it leaves 8 of 20 successes for guided evolution and 4 of 20 for each other policy. Comparing the same tasks and seeds, guidance gained five successes and lost one against ordinary evolution. Against random sampling it gained six and lost two. Four guided successes came directly from the original claim, two from independent draws, two from crossover and four from repair.

**What this tells us about discovery.** Guidance solved Ratio, which random sampling missed. Random sampling solved Phase, which both evolutionary searches missed. They covered the same number of distinct tasks. No winner needed the auxiliary register. On Mirror the search found equality, a simpler solution than our supplied auxiliary counter. Every method missed Two phases, even though the language can express the hand proof. Require $R-L\ge 1$ in state 0 and $R-L\ge 2$ in state 1.

These are small, designed controls. Enumeration repeats the same order for all four seeds. Its first 80 slots contain the bare goal, 24 singles, 51 pairs and four triples. None reaches a coefficient of magnitude two, a congruence or the auxiliary register. Its result depends on that ordering. We make no general claim that evolution beats enumeration or random sampling.

## How two failed ideas combined on Ratio

Open the notebook, choose **Evaluation → Evaluate Notebook**, then choose **Ratio** in Comparison. At the full budget click **33** under seed 1 for guided evolution. Lineage and Step test let you replay the following calculation.

Start at $(L,R)=(0,2)$. A zero sends the pair to $(L+1,R+2)$. A one sends it to $(0,R-2L)$. We want $L\le R$ after every finite word.

1. Proposal 3 asked for $-2L-R$ even, equivalent to $R$ even. Proposal 16 retained this condition through crossover with proposal 5. A further clause applied only in state 1.
2. The state $s=0$, $L=R=2$ passes proposal 16. Reading a one gives $(0,-2)$, violating the goal. This breaks induction. It supplies no input word that reaches the offending state.
3. Proposal 33 tried to exclude the bad state by adding $R-2L\ge -1$. The retained parity condition forces $R-2L$ to be even, so in fact $R-2L\ge 0$. Zero preserves the difference and evenness. One sets the new left register to zero and the right to that nonnegative even difference. This proves the original goal.

Removing parity admits $(1,1)$, which a one sends to $(0,-1)$. Removing the bound admits $(2,2)$ again. The state-1 clause is dispensable. The [Lean file](../examples/d2/EvolutionRatio.lean) includes the original and reduced proofs. The hand solution simply adds $R\ge 2L$. Other runs found this directly. The combination mattered within this particular history.

### Which parts of successful proposals did work?

After recording the scores, we [tested every proper subset](../examples/d2/evolution-deletions.json) of the clauses of each of the 13 distinct winning task and hypothesis pairs, keeping the helper update fixed. Lean checked seven distinct successful reductions. All eight winners with multiple clauses could drop at least one. Only the Ratio example above still needed two of its original clauses. This tests necessity within each proposal. A different formula can still be shorter. The audit never supplied candidates to the search.

## Fixed engineering calibration

The [previous comparison](D2-proof-memory.md) left only one stronger relation consistent with the starting values. Here a candidate can add up to three linear inequalities or congruences to the goal, condition them on the machine state, and define one auxiliary register whose value follows the bits. Many hypotheses can pass the initial test. Can the search find one preserved by every next bit?

The scope is [Claude's reviewed induction format](https://github.com/smangano/numlogic/blob/ec9dfea/MESSAGE_BOARD.md#L25420-L25452), applied to known elementary word examples. The supplied goal is always $L\le R$. The generator may vary the hypothesis and auxiliary update. The induction rule, language, examples and goals come from the designers. This implements directed proof search. The blind concept experiment, any campaign on open machines and D2.5 remain separate.

### What is fixed before testing the policies

* Use the [plan](../examples/d2/evolution-plan.json) once. Six known positives and two known negatives. Include the previous weak goal #7 under the name Doubling. Keep the [hand solutions](../examples/d2/evolution-controls.json) outside all search inputs. Check these separately in Lean.
* First test all words through six bits in length and lexicographic order, including the empty word. Require a Lean refutation before removing a false target. Failure to find a word leaves a target eligible.
* On each eligible target run four policies, seeds 0–3, at most 80 proposals per run. Count the bare goal first and charge duplicates. Stop each run at its first successful candidate or exhaustion. Stop the calibration on a checker failure or an unverified success. Keep failed runs. No post-result tuning or follow-up targets.
* Compare deterministic small-first enumeration, independent random proposals, evolution with mutation and crossover, and evolution with a repair operator that uses a parent's failed obligation. Share the draw at each fresh slot across stochastic policies. Start both populations from the same eight independent proposals after the bare goal. Reserve every tenth slot for another independent draw and give each injection a turn as a parent. Keep separate archive cells for different clause counts, guards, auxiliary use and modular tests. Each run starts cold. A shared score can guide selection but never certify a claim.
* Compare proved targets and paired gains and losses at the same proposal budget. Break down first successes by origin. Enumeration is repeated only to align the paired table. Its four copies give one deterministic observation. Compare with the supplied proofs. Inspect the entire log, including unused clauses and counterexamples to induction. No timing or generalization claim.
* The software must check the initial condition, preservation under both digits in both states and recovery of the original goal on **all finite words**. It must reject altered proof targets, dishonest witnesses, malformed hypotheses, inconsistent ancestry and changes to the saved counts. A broken induction step is evidence against a hypothesis. It can refute the machine goal only with an actual input word.

## Reproduce the comparison

From `orbit-evolution-lab/` use Python 3 with the repository's Lean toolchain (4.29.0, including `leanchecker`). The Wolfram viewer reads local files. The replay commands work without Wolfram or Z3.

```sh
p=examples/d2/evolution-plan.json
r=examples/d2/evolution.json
python3 -B -S d2.py evolve "$p" --check "$r" --replay
python3 -B -S d2.py evolve "$p" --controls examples/d2/evolution-controls.json
python3 -B -S d2.py evolve-task examples/d2/weak-07.json --name Doubling
```

Omitting `--replay` from the first command checks the log's structure, scores, ancestry, concrete failures and archive decisions. It trusts recorded solver successes. With `--replay` the [Lean generator](../oel/d24lean.py) reconstructs every distinct result from typed data. A successful proof must establish the initial hypothesis, preservation under both bits in both states and the original comparison for every finite word. Every refutation computes the actual input. The helper is absent from the conclusion. For a single task and either `{"candidate": ...}` or `{"word":[0,0]}`, `python3 -B -S d2.py evolve-proof task.json evidence.json` emits the checked Lean source.

Fresh searches and fresh deletion audits also need a `z3` executable on the path (4.15.4 here). To reproduce either without changing the original files, use

```sh
python3 -B -S d2.py evolve "$p" > /tmp/d24-run.json
python3 -B -S d2.py evolve-deletions "$p" "$r" > /tmp/d24-subsets.json
```

### What a candidate can say

The [machine](../oel/d24lang.py) starts at `[s,L,R]`. Row `2*s+bit` holds the next state and two triples. Each triple `[a,b,k]` gives $aL+bR+k$ using the old registers. A helper `aux = [p,z,o]` starts at zero and updates to $pH+z$ on zero or $pH+o$ on one.

Each additional clause `[guard,a,b,c,m,d]` constrains $v=aL+bR+cH$. A guard of −1 applies everywhere. Otherwise the clause applies only in that state. For $m=0$ require $v\ge d$. For positive $m$ require $v\equiv d\pmod m$. The validator accepts up to three clauses, coefficients of magnitude at most four, bounds of magnitude at most eight, moduli 2 through 6 and helper entries of magnitude at most three.

The [generator](../oel/d24search.py) uses a smaller grammar. Coefficients have magnitude at most two, absolute sum at most three and at least one unit entry. Bounds run from −2 to 3. Congruences use 2 or 3. Helpers use $p$ in $\{0,1\}$ and offsets from −1 to 1, excluding two zero offsets. Unused helpers become zero. Enumeration sums the clause costs $|a|+|b|+|c|+|d|+m$ plus one for a guard and two for using $H$. The code fixes the ordering of ties.

### How candidates survive

The [checker](../oel/d24check.py) rejects duplicates and tests the real start. On both states and bits, with $L,R$ from −2 to 3 and $H$ from −1 to 1, the score rewards the fraction of admitted transitions preserving the candidate. Every survivor goes to Z3 over unbounded integers. The checker reruns any proposed failure using the actual update. Of 5,485 slots, 267 repeated candidates, 2,526 failed at the start and 2,652 failed on the grid. All 40 survivors produced verified proofs, counting repeated results across runs.

Within an archive cell the higher score wins, then lower cost, then earlier arrival. The two evolutionary methods normally select the better of two sampled parents. Every tenth proposal is fresh and gets the next turn as a parent if search continues. Crossover takes precedence every fourth slot when possible. Guided evolution can use remaining slots divisible by three to address a failed obligation. It can relax a violated clause or try a bound separating the failed step's source from the real start. The proposed edit consumes its slot even if it fails. None of the policies reads the hand answers, previous runs or the later deletion audit.

### Precedents and limits

[David, Kroening and Lewis, §5.3](https://arxiv.org/pdf/1508.07829#page=8) combine candidate testing, genetic programming and direct search in program synthesis. [Garg et al., ICE, pp. 5–9](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=5) explain why a failed preservation check supplies an implication between states. Rejecting the pre-state is one possible repair. Admitting the successor can also work. [Mouret and Clune, §3](https://arxiv.org/pdf/1504.04909#page=3) and [QDax's implementation](https://github.com/adaptive-intelligent-robotics/QDax/blob/46b8feecae26d79414ce7a1ce731e5cfbeb9837d/qdax/core/containers/mapelites_repertoire.py#L202-L244) retain high performers in different cells. The one-in-ten independent sample follows the lab's [earlier design](../D2-CONCEPT-INVENTION.md). Bounded search over unbounded integer registers carries no completeness guarantee. This is a calibration of established techniques. No new mathematics or search algorithm is claimed.
