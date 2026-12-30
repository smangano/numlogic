# D2.5b · Generated machines and minimum proof size

**Follow-up.** [D2.5c](D25c-houdini.md) reuses these held-out tables. A deterministic control with a different search budget found proofs within the original clause limit on all 360 machines.

**Giving credit to useful failures changed which machines OEL proved, with little change in the number of wins.** Across 720 matched trials, Retained won 24 that Guided missed and lost 23 that Guided won. The extra win came from a gain of five on the simplest problems and a loss of four where a proof needs two extra clauses.

[Open the Wolfram notebook](../wolfram/D25Generated.nb) · [See a parity proof](#a-bound-becomes-a-parity-condition) · [Inspect the training example](#a-different-three-clause-proof) · [Check the minimum on M1441](#an-example-to-inspect) · [Replay the results](#reproduction)

## What the searches found

Each policy had two attempts on each of 360 held-out machines, with up to 80 proposals per attempt. The first three columns count successful attempts out of 240, grouped by the **minimum** number of extra conditions needed for induction in the search language. A search can use more conditions than the minimum. The last column counts machines for which only that method found a proof across both attempts.

| Policy | One | Two | Three | Wins / 720 | Machines / 360 | Exclusive machines |
|---|---:|---:|---:|---:|---:|---:|
| Random | 52 | 1 | 0 | 53 | 49 | 13 |
| Guided | 64 | 11 | 0 | 75 | 64 | 5 |
| Lower cost | 67 | 8 | 0 | 75 | 61 | 4 |
| Winners | 70 | 6 | 0 | 76 | 62 | 0 |
| Retained | 69 | 7 | 0 | 76 | 66 | 3 |
| Shuffled | 68 | 6 | 0 | 74 | 61 | 0 |

**Does learning from failed ancestors help?** Winners learns from successful formulas. Retained also learns from failures that contributed a necessary clause to a later success. Against Winners, Retained gained 13 trials and lost 13. Against the shuffled credit control it gained 16 and lost 14. Against lower cost it gained 25 and lost 24. Five wins per policy came before proposal 12, when the parent preference could first affect the outcome. These results give little reason to favor the learned preference. The two draws for each machine and the shared templates limit what can be inferred from small differences.

**Does it matter for discovery?** Retained solved 17 machines Guided missed and missed 15 Guided solved. Together the six policies covered 103 machines, including 90 of the 120 one-clause cases and 13 of the 120 two-clause cases. Random search contributed 13 machines no other method solved, 12 in the simplest class and one in the two-clause class. This gives a concrete reason to keep independent draws. The combined search had six times the proposal allowance of any one policy. A comparison at equal total cost would require its own experiment.

**Where did the search struggle?** All six policies missed every three-clause test machine and all 48 test machines whose supplied proof used the auxiliary register. It is possible that some of those 48 also have proofs without that register. Conversely, 209 of the 390 wins on one-clause tasks used more clauses than necessary. Solving a problem, finding its shortest proof and inventing a method that transfers are different objectives.

## What was checked

Guided solved 419 of 1,800 training machines in 5,400 trials. Of 600 machines at each size it solved 375, 42 and 2 respectively. Among 360,567 distinct nonempty training examples, counted once per machine, there were 561 winners and 372 credited failures from 191 machines. Only M1579 and M1629 yielded training proofs in the largest class.

Lean checked 2,160 supplied proofs, 879 distinct training certificates including successful clause deletions, and 185 distinct evaluation certificates accounting for 429 successful trials. The checks include kernel replay and an axiom audit. Separate Python and Wolfram implementations established every finite lower bound. The lower-bound computation is outside Lean.

The [plan and generator](https://github.com/smangano/numlogic/commit/ddef258) preceded the searches. Validation caught an omitted zero threshold on the independent coordinate, [corrected before the trials](https://github.com/smangano/numlogic/commit/54536af). We [fixed the search code](https://github.com/smangano/numlogic/commit/0496fea) and saved the training history and weights before evaluation. The first Lean replay stopped at M0157 because `omega` could not close an integer implication. We allowed `grind` as a fallback on the same proof obligations. We reconstructed the scheduled evaluation from the saved weights and seeds, checked that the recovered 420-trial prefix and the affected batch agreed, and verified the proofs. No policy, budget or label changed.

## A bound becomes a parity condition

Only Guided solved **M0993** in this comparison. In the [notebook](../wolfram/D25Generated.nb) open **Machine**, enter **M0993**, and choose **Guided** and replica 1. The [two Lean proofs](../examples/d2/GeneratedM0993.lean) establish $L\le R$ after every input word, starting from state 0 with $(L,R)=(-1,0)$.

| Proof | State 0 | State 1 |
|---|---|---|
| Supplied | $L\le-1$ | $L\le-3$ |
| Guided, proposal 27 | $L\le-1$ | $L\le-1$ and $R$ even |

Proposal 4 tried to keep $-2L-R$ even everywhere. This just says that $R$ is even. It fails because reading zero in state 0 sets $R$ to $-1$. Proposal 25 confined the parity test to state 1. It still allowed state 0 with $L=R=0$, where reading zero breaks the goal. Proposal 27 added the global bound $L\le-1$.

Why does parity help? Reading one in state 1 returns to state 0 with

$$
L'=4L-2R+3,\qquad R'=2L+4.
$$

The new gap is $2(R-L)+1$, so order is safe. But we also need $L'\le-1$. When $L\le-2$, the inequality $R\ge L$ gives $L'\le2L+3\le-1$. The only remaining case is $L=-1$. Then $R\ge-1$ and evenness forces $R\ge0$, just enough to get $L'\le-1$. The condition costs little to maintain. Entering state 1 sets $R$ to $-4$ and staying there leaves $R$ unchanged.

The hypotheses are incomparable. In state 1 the pair $(-1,0)$ passes only the generated proof and $(-3,-3)$ passes only the reference. Neither pair needs to occur in an actual run. This is an example of the original Guided rule finding a different reason for induction on a held-out machine. The learned policies missed it on both seeds.

## A different three-clause proof

On training machine **M1629**, Guided found a proof at proposal 66 of replica 1. The [Lean file](../examples/d2/GeneratedM1629.lean) checks both the reference and the search result. Each requires $R-L\ge1$ everywhere and $R-L\ge2$ in state 1. Their remaining conditions differ.

| Proof | Third condition |
|---|---|
| Supplied | $R\le0$ |
| Found by search | $2L+R\le1$ |

The search condition is strictly weaker given the other clauses. Indeed, $L\le R-1$ and $R\le0$ imply $2L+R\le -2$. In the reverse direction, state 0 with $L=0,R=1$ satisfies the new invariant and violates the supplied one.

The search first tried $2L+R\le1$ at proposal 15. Its attempt at 18 added $R-2L\ge1$. At 45 it added $R-L\ge1$. That still allowed state 1 with $L=-2,R=-1$, where bit zero sends the registers to $(2,1)$ and violates the goal. At 66 it replaced the condition from 18 with the state-1 gap of two. The final proof kept clauses first tried at 15 and 45. This happened while generating training data, before any policy learned from it.

## Plan fixed before the comparison

[Claude's review of D2.5](https://github.com/smangano/numlogic/commit/3461767) identified two issues with [the six public examples](D25-learning.md). They supplied only twelve distinct nonempty winning formulas and all six hand proofs used at most two extra clauses. Implement the proposed generated population as a supervised calibration. The question is whether learned preferences help when we know the minimum proof size, including cases where the simplest formulas cannot work.

* Freeze the [plan](../examples/d2/generated-plan.json). Generate 600 training and 120 evaluation machines for each minimum of one, two and three extra clauses. For sizes two and three, one fifth of the supplied proofs use the helper. This does not imply that the helper is necessary. Small generator checks used separate seeds to check acceptance, without searching for proofs. Stop on unfilled quotas, a failed certificate or an inconsistent replay.
* Plant sufficient conditions in two-state affine machines with both states reachable. Check the supplied proofs separately in Lean. Keep only machines where the finite test below rules out every smaller candidate in the D2.4 **generator**. This biases the population toward problems with short counterexamples to inadequate proofs. The counts measure complexity in this language alone.
* Split by the linear part of the transition table, ignoring initial values, constants, state and outgoing digit permutations and the coordinate reflection $(L,R)\mapsto(-R,-L)$. For autonomous gap recurrences use just the gap multipliers and state transitions. Assign a whole group to one side by a fixed hash. Exclude duplicate tables even within a side. These restrictions do not identify all mathematical equivalences. Training and evaluation share generator templates.
* Obtain three ordinary guided histories per training machine. Fit the three [D2.5](D25-learning.md) models once, using observed proof attempts only, deduplicated within each machine. Credit a failed ancestor only when it shares a clause whose individual deletion from a search winner admits a checked preservation failure. Preserve winners and shuffle the same number of extra labels within each training machine for one control. No planted formula or proof size enters any policy. Freeze the model before evaluation.
* Evaluate all six policies on two fresh matched draws per evaluation machine. Each task gets its own random streams. Keep the 80-proposal cap, charge duplicates and stop each trial on the first success. Verify discovered solutions in Lean. Preserve every result, including failures. Record the digest of the full history of every run plus the solver responses needed to reconstruct it.
* **Primary comparison** is Retained against the original Guided rule, by paired gains and losses over 720 matched machine and seed pairs. Also give distinct machines solved, results by minimum clause count, outcomes versus Winners, the shuffled control and lower cost, and the cases that finish before selection. Distinguish more wins on the same problems from finding different proofs. No independent-sample claim about repeated seeds or related machines. Stop after the planned comparison. No further tuning, larger policies or open targets in this milestone.

## How the machines are generated

The [generator](../oel/d25bgen.py) chooses an integer change of coordinates from $(L,R)$ to the gap $g=R-L$ and $P=aL+bR$ with $a+b=\pm1$. In each state it selects lower thresholds on one or both coordinates. It maps the nonnegative excesses above the current thresholds to nonnegative combinations plus nonnegative constants, then adds the destination thresholds. If only the gap is constrained, the other coordinate can change freely. Changing coordinates back gives an ordinary affine table. Both states are reachable and each has an edge to the other. The size limit rejects coefficients outside the machine language.

In the helper template, $H$ starts at zero. Each bit sets it to zero or $-1$, in a randomly chosen order. The reference requires $L\ge 2+H$ and $R\ge 3-H$. The three-clause version also requires $g\ge 1$. Write $S=L+R-5$ and $T=g-w$ where $w$ is zero for two clauses and one for three. Both are nonnegative under the hypothesis. A transition sets

$$
L'=2+H'+aS+bT,\qquad R'=3-H'+cS+dT
$$

with $c\ge a\ge0$ and $d\ge b\ge0$. This preserves both bounds and makes the next gap at least one. Each supplied certificate is checked against the resulting integer table, independently of the generation argument.

We checked that all 2,160 tables are distinct. The 1,713 training groups and 351 evaluation groups do not overlap. All 6,120 machine and replica combinations have different seeds. **Proof templates overlap.** In 298 of 360 test cases the planted formula occurs literally in the training answer key, including all 120 one-clause cases, 90 two-clause cases and 88 three-clause cases. The learner receives neither answer key. The experiment measures selection on new tables within familiar templates.

## Why the lower bound works

A valid strengthening of $L\le R$ contains every reachable state. For each of the 16 helper updates, use every word of length zero through four to obtain 31 mandatory points including $H$. Also consider triples $(s,L,R)$ with $-4\le L\le R\le6$ from which a one- or two-bit continuation leads to $L>R$. A valid invariant must reject such a triple at **every** helper value because the real transition ignores the helper. Test $H=-1,0,1$ at each one.

For each update retain every allowed single clause that accepts all mandatory points. Represent the forbidden points that it still accepts by a bit mask. Conjunction intersects masks. If even the best choice of up to $k-1$ clauses still accepts a forbidden point, for every update, no such conjunction is inductive. The empty conjunction covers the bare goal. Clauses independent of the helper are considered under every update. Passing a finite sample establishes no upper bound. That direction requires the actual induction proof.

The grammar has 50 coefficient triples, three guard options and eleven choices of bound or residue, hence 1,650 single clauses. For each normal and guard the strongest admitted inequality suffices. For a fixed number of clauses, a mask containing another mask can never improve the minimum intersection. The [literal check](../tests/test_d25bmin.py) compares against all admitted singletons and pairs without these shortcuts on a three-clause example. A subset deletion audit by itself cannot establish minimality because a different clause might replace two of the original ones.

### An example to inspect

Machine **M1441** starts with $s=0,L=1,R=2$. The [reference proof in Lean](../examples/d2/GeneratedM1441.lean) requires $L\ge1$ everywhere, $R-L\ge1$ in state 0 and $R-L\ge3$ in state 1. A state with $s=0,L=R=-4$ satisfies the bare goal. Bit zero sends it to $L'=-11,R'=-16$, so an inductive hypothesis must exclude it. This point need not itself be reachable.

There are 75 such bad triples on the test grid. Expanding each at three helper values gives 225 forbidden points. Every pair of allowed clauses that accepts the required positive points still accepts at least four of those 225 points, even with the best helper. This rules out every shorter proof in this grammar. The minimum counts **extra conjuncts** alongside the fixed goal. It says nothing about the shortest Lean proof, larger coefficients or a different induction rule.

One near miss in **Minimum** uses $2L-H\ge2$ and $R-L\ge1$ with the helper set to $-1$ after either bit. It admits $(s,L,R,H)=(1,1,3,0)$. Reading a one gives $(0,-1,0,-1)$. Reading a zero next gives $(0,-3,-4,-1)$, violating the goal. The reference rejects the first state because a gap of two is too small in state 1. The two-bit continuation refutes the smaller candidate's use as an invariant. It does not refute the original claim.

## Reproduction

Open [D25Generated.nb](../wolfram/D25Generated.nb) in place and choose **Evaluation → Evaluate Notebook**. In **Coverage**, inspect the machines solved by just one policy. The budget slider shows prefixes of the evaluation runs with the trained model fixed. Training uses the complete training histories. The Minimum view computes a finite lower bound for the selected machine in Wolfram. Word trace shows what actually happens from the specified initial state.

From `orbit-evolution-lab/` use Python 3, the pinned Lean 4.29.0 toolchain including `leanchecker` and, for fresh searches only, a `z3` executable. No Python packages are required. These commands check the [population](../examples/d2/generated.json), the [compact run records](../examples/d2/generated-learning.json) and a single test history.

```sh
p=examples/d2/generated-plan.json
c=examples/d2/generated.json
r=examples/d2/generated-learning.json
python3 -B -S d2.py generate "$p" --check "$c"
python3 -B -S d2.py generated-learning "$p" "$c" --check "$r" --replay --workers 4
python3 -B -S d2.py generated-trace "$c" "$r" M1441 guided 1
```

Without `--replay` the second command verifies the entire finite calculation and the training and evaluation records, trusting recorded solver successes. With `--replay` it also regenerates the Lean proofs from typed inputs, runs the kernel checker and checks the axiom reports. The first command accepts `--replay` to check just the reference proofs. The last command reconstructs one full proposal history, including parent votes and failures. It checks the saved digest of that trial. Use the full replay to establish the proofs.

For a fresh reproduction, send output to new files. The second command repeats the reference checks before fitting.

```sh
python3 -B -S d2.py generate "$p" --workers 4 > /tmp/d25b-corpus.json
python3 -B -S d2.py generated-learning "$p" /tmp/d25b-corpus.json --workers 4 > /tmp/d25b-results.json
```

The [driver](../oel/d25b.py) processes training examples one machine at a time. It accumulates the same positive and background feature counts as the [D2.5 model](../oel/d25model.py). All model weights and credited examples depend on the training searches alone. A digest binds the resulting training records before evaluation. Solver counterexamples may vary across versions. Replays check recorded failures using the real updates and reconstruct complete trials without calling Z3.

The [Wolfram test](../wolfram/D25GeneratedTest.wls) can also recompute every minimum witness using a separate implementation. From the same directory run

```sh
WolframKernel -noinit -noprompt -script wolfram/D25GeneratedTest.wls --lower
```

## Prior art and scope

[Wei et al., §3.4](https://arxiv.org/pdf/2509.21629#page=6) generate training programs with separate seeds, verify them and extract invariants. See their [public data interface](https://github.com/Anjiang-Wei/Quokka/blob/1c24388aacd31815063866426ffaff75bcb8dfeb/baselines/batch_invariant_generation.py#L166-L190). [Garg et al., ICE, pp. 8–9](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=8) test bounded hypotheses against finite constraints. [Neider et al., Sorcar, pp. 9 and 15](https://madhu.cs.illinois.edu/Sorcar.pdf#page=9) discuss the minimum number of conjuncts for a sample and hitting sets of counterexamples. We apply these established techniques to a known induction format. This is a generated benchmark and software calibration. It supplies no claim of a new theorem or a general measure of mathematical difficulty.
