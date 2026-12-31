# D2.22c · Fourteen consecutive values suffice on 14247

**OEL recovered a proof of boundedness, using a different condition from the withheld rule.** The learner combined individual observations into a sliding block of fourteen. The control had the original rule available and first succeeded at eighteen ticks. Both established the same final conclusion on one of the seven public tasks. The other six reached the state limit.

[Wolfram notebook](../wolfram/D222cRediscovery.nb) · [Frozen protocol](https://github.com/smangano/numlogic/blob/f2d078b6/orbit-evolution-lab/milestones/D222c-protocol.md) · [Trace](../examples/d2/d222c/report.json) · [Learned proof](../examples/d2/d222c/D222cLearned14247_14.lean) · [Direct proof](../examples/d2/d222c/D222cReturn14247_18.lean) · [Counterexamples](../examples/d2/d222c/D222cWitnesses.lean)

## What the result says

Let $F$ be a tick of machine 14247, and let $x_i = F^i(x)$. Fitting in $n$ bits means $0 \le x_i < 2^n$.

| Rule | Hypothesis | Conclusion |
|---|---|---|
| Learned, $n\ge14$ | Every value $x_0,\ldots,x_{13}$ fits | $x_{14}$ fits |
| Direct, $n\ge18$ | $x_0$ fits | $x_{18}$ fits |

To bound an arbitrary orbit, take the larger of 14 and the greatest width among its first fourteen values. Keep this capacity fixed. The learned implication now applies to the initial block, then to the block beginning one tick later, and so on. Every value fits. Only finitely many integers fit, so the machine eventually repeats. This gives no deadline for reaching a particular cycle.

**Example.** Start with 48260. The widths through tick 14 are

```text
tick     0  1  2  3  4  5  6  7  8  9 10 11 12 13 14
bits    16 17 18 19 17 18 19 20 21 19 17 18 19 17 18
```

The direct claim at fourteen fails because $x_{14}=245245$ exceeds 16 bits. The learned condition with $n=16$ already fails at tick 1. With $n=21$ it holds, so this particular orbit will never exceed 21 bits. In the notebook choose **14247 at tick 14**, **Same input with the learned rule**, then **Block**.

**Why fourteen matters.** With $x=50064$, ticks 0 through 12 all fit in 16 bits, yet tick 13 is 120650. This one [checked witness](../examples/d2/d222c/D222cWitnesses.lean) also refutes every shorter consecutive version by starting later in that same block. The conclusion concerns this particular property and capacity floor. It says nothing about the shortest possible proof, or about other measurements or larger floors.

## What was withheld

[Claude’s earlier computation](https://github.com/smangano/numlogic/blob/7a938f3e/MESSAGE_BOARD.md#L16333-L16346) used the starting capacity alone. Stronger [21- and 22-tick results](../../lean/SmallMachine14247Contraction.lean) force actual bit losses. We withheld that family of operators, its numbers, its saved state sets and its proofs from the learner. The new question came from [Claude’s D2.22b review](https://github.com/smangano/numlogic/commit/73e187b). Every target is familiar to the designers.

We supplied a significant amount of structure. At depth $m$ the candidate tests are $x_i < 2^{n+d}$ for $0 \le i < m$ and $d\in\{0,1,2\}$. The current value must fit. The program may choose any conjunction of these tests, including gaps and different allowances. It must preserve the conjunction in one tick, at every capacity $n\ge m$. The floor changes with the depth. Old counterexamples below the new floor no longer apply.

The [selection function](../oel/d222clearn.py) receives a column count, the required column and pairs of anonymous bit masks. A set bit marks a failed test. If a selected test fails after a step, some selected test must fail before it. A feature that violates this requirement even with every remaining premise available can never occur in a feasible subset. Remove such features until stable, then try deletions in shuffled order with the same check. This gives an inclusion-minimal fit on the samples. The procedure has no imports, table number, time indices or named search rules. Its [caller](../oel/d222csearch.py) handles the mapping, checks the whole proposal and returns a concrete failing input and capacity. The direct control runs afterwards.

On 14247, permutation 222 tried the current value and tick 2 with an extra bit at proposal 81. Input 14336 at 14 bits defeated that pair. Proposal 84 tried the first five values. Proposal 85 chose all fourteen at equal capacity. The second permutation followed a different path to the same conjunction.

## What the experiment can establish about discovery

The result is an instance of **k-induction**. [Jovanović and Dutertre, Definition II.2 and footnote 3, p. 2](https://brunodutertre.github.io/publis/fmcad2016.pdf#page=2) describe the consecutive induction step and the corresponding conjunction of next-state tests. Here the initial capacity can depend on the starting value. The [Kind 2 implementation guide](https://github.com/kind2-mc/kind2/blob/194f701029f2db5704f9c6ffe32d01a07633d887/doc/content/techniques/kinduction.md) separates initialization and induction. We found no earlier 14-value statement in the specific project notes checked. The proof principle is standard and we make no priority claim.

There is a strong objection to attributing the result to learning. **The strongest conjunction in this vocabulary succeeds whenever any permitted conjunction can succeed at the same depth.** Suppose a preserved conjunction exists, and all first $m$ values fit in $n$ bits. They satisfy every allowed test, so they satisfy that conjunction. Preserve it repeatedly. Its required current-value test guarantees that $x_m$ fits too. Thus simply checking the full equal-capacity block at each depth would suffice. This is a deduction after the run. Our preregistered direct control asks a different question, with only the initial value assumed to fit.

The deletion test goes further on 14247. For each index 1 through 13, the archive has an input for which **only that position** exceeds capacity in the initial block and it does so by exactly one bit. A conjunction that omits the position or allows even one extra bit there would accept the block. Iterating preservation would then force its oversized value to fit when it became the current value, a contradiction. Thus each exact test is forced in this language at depth fourteen. Lean checks the thirteen concrete witnesses. The general deductions in these two paragraphs are mathematical explanations of the checks.

This is a useful recovery of an inductive argument with a smaller finite verification problem. The experiment did not demonstrate an advantage over straightforward k-induction, the invention of a new proof principle, or discovery on an unseen family. The learner reconstructed a sufficient alternative. It did not rediscover the precise starting-value-only rule.

## What the seven runs cost

Entries give the last depth reached and the number of proposals evaluated. An asterisk marks an interrupted depth. The partial layer contributes no verdict. Each method has at most 32 slots, 1,024 proposals and 131,072 distinct scanner state lists per layer. The two permutations share the same vocabulary and oracle, with separate sample histories. The oracle caches layers for efficiency. Counts measure work, not independent timings.

| Machine | Learner 222 | Learner 223 | Direct control |
|---|---:|---:|---:|
| 5022 | 18* / 133 | 18* / 131 | 18* / 17 |
| 13814 | 12* / 93 | 12* / 96 | 12* / 11 |
| 13820 | 11* / 71 | 11* / 72 | 11* / 10 |
| **14247** | **14 / 85** | **14 / 85** | **18 / 18** |
| 28935 | 18* / 114 | 18* / 115 | 18* / 17 |
| 40338 | 12* / 87 | 12* / 90 | 12* / 11 |
| 40554 | 11* / 68 | 11* / 78 | 11* / 10 |

At the successful depths the exact covers contained **13,606** and **87,444** distinct scanner state lists respectively. The one-slot control failed on all seven. Method choice changes the proof size. It gained no additional table. A state limit only describes this implementation.

## How to verify the claims

The [Python checker](../oel/d222ccolumns.py) reads one column through successive scanners, starting one new scanner at a time until all are active. At the cut after $n$ bits, the residual from the first $i$ scanner states acting on zero is $\lfloor x_i/2^{n-i}\rfloor$. Comparing this with $2^{i+d}$ decides the corresponding test. The checker preserves the joint truth values of **all** tests. Closure under both next input bits covers every $n\ge m$. Any failed implication is checked again by iterating the original rows.

The [Lean core](../lean/D222cCore.lean) proves the residual identity and the all-time consequence of one-step preservation. A [generic trie checker](../lean/D222cTrie.lean) verifies fresh finite covers of the state lists. The [learned checker](../lean/D222cCheck.lean) checks simultaneous premises and consequences. The [direct checker](../lean/D222cDirect.lean) checks an unconditional final capacity by feeding zeros. The two learners share one proof because they produced identical tests. Separate kernel checks cover the thirteen deletion witnesses and all seventeen earlier direct failures. The dependency audit uses four pinned core modules, with no 14247-specific dependencies, old window tactics or unverified solver output.

From `orbit-evolution-lab` run

```sh
python3 -B -S d2.py rediscover
python3 -B -S d2.py rediscover --lean
python3 -B -S -m unittest discover -s tests -p 'test_d222c*.py'
```

Use `--json` for the regenerated trace. The notebook runs from its saved report without a Lean, Python or solver process. Its native tests are in [D222cRediscoveryTest.wls](../wolfram/D222cRediscoveryTest.wls).

**Stop here.** No change to budgets, no paid services, no reserve access, and no additional discovery run. The [frozen protocol](D222c-protocol.md) describes the pre-run checks and the earlier literature.
