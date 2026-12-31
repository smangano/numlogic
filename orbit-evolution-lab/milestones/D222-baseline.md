# D2.22a · What could evolution add to these proofs?

**Enumeration recovered 10 of 30 repetition proofs. The existing scanner-state solver recovered those ten and three more.** Of the remaining 17, Lean rules out this entire language at both strides on 14. Only three tasks in two families could still yield an extra proof using the same counts. None of the three is a literal missing-bound task.

[Open the Wolfram notebook](../wolfram/D222Baseline.nb) · [Pre-run protocol](https://github.com/smangano/numlogic/blob/aaec6a2e/orbit-evolution-lab/milestones/D222-protocol.md) · [Published list](https://github.com/smangano/numlogic/blob/aaec6a2e/orbit-evolution-lab/examples/d2/d222/tasks.json) · [Full results](../examples/d2/d222/report.json) · [Ceiling proofs](../examples/d2/d222/D222Baseline.lean) · [Exclusions](../examples/d2/d222/D222Misses.lean)

## What went missing?

In [D2.21](D221-depth.md) we rediscovered a measurement on 40338. An existing theorem did the hard work of proving that it stayed bounded. [Claude suggested](https://github.com/smangano/numlogic/commit/933ef16c) removing the supporting proof and asking for a replacement. We used [lfind's evaluation locations](https://cseweb.ucsd.edu/~lerner/papers/lfind-oopsla2022.pdf#page=14) as a model. Here we normalize the question to the same task on each table.

Give a method only the six transition rows. It must supply a proof that for every start there is a bound on **all** future values. The bound can depend on the start. A deterministic orbit with finitely many possible values repeats. There is no credit for predicting a proof, fitting observations, producing a conditional statement or quoting the existing solution.

The [extractor](../oel/d222tasks.py) found 54 source bindings for 30 tables among explicitly retired families. A binding is one location paired with one table. An entire family may share a theorem. Several proofs may settle the same table. The first applicable row classifies each table once.

| Task | Tables | Enumeration at 2,048 | At 20,480 | Scanner fit | Window | Both strides ruled out |
|---|---:|---:|---:|---:|---:|---:|
| Supply the missing bound | 5 | 0 | 0 | 1 | 0 | 4 |
| Replace a certificate | 4 | 2 | 2 | 3 | 0 | 1 |
| Reprove the whole goal | 21 | 8 | 8 | 9 | 0 | 9 |
| **Total** | **30** | **10** | **10** | **13** | **0** | **14** |

Only the first five literally remove the premise of [repeat_of_bounded](../../lean/SmallMachineBound.lean#L16-L21). Of those, the direct solver supplies [23649](../examples/d2/d222/D222Baseline.lean#L306-L324). For **315, 10134, 13815 and 40374** no formula of the specified form can work, even with unlimited copies of the terms. The two other groups test whether a different bound can recover eventual repetition. The test does not require reconstructing a specific deadline, period or original helper.

## A successful measurement

On **321**, proposal 228 counts the written bits, adds one for each zero read just after a zero (initialize the previous bit to zero), then adds one if the scanner finishes in state 2. Read the word low bit first. Do not include the scanner's two flush steps in the measurement.

| Tick | Value | Width | Price | Price at the start of this time class |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 2 | 2 |
| 1 | 2 | 2 | 3 | 3 |
| 2 | 3 | 2 | 2 | 2 |
| 3 | 2 | 2 | 3 | 3 |

The price rises on the first tick. The [certificate](../examples/d2/d222/D222Baseline.lean#L9-L49) proves that two ticks cannot raise it on **any** input. Every even tick therefore fits in two bits and every odd tick in three for this start. In the notebook choose **Orbit**, 321 and 1. Switch to **Scanner** to see a second proof with a one-tick comparison. Inspect any tick under **Read bits**.

## A failure that more search cannot repair

Each proposed formula starts with width and adds any multiset of 29 counts. A count can depend on a digit, the preceding digit, position parity, parity of the ones already read or the current scanner state. Some counts test the final state. Nonnegative integer coefficients amount to repeating terms.

On **40338**, one short orbit tells the story.

$$
10\ \longrightarrow\ 13\ \longrightarrow\ 14\ \longrightarrow\ 21\ \longrightarrow\ 46.
$$

For stride two we would need $P(14)\le P(10)$ and $P(46)\le P(14)$. Yet the binary word changes from $1010$ to $101110$. Width gains two. **None of the 29 counts decreases between the endpoints.** Consequently $P(46)\ge P(10)+2$. Stride one would imply stride two and so fails as well. Try **Exclusions**, 40338, stride 2, then switch among the counts. The separate [W matcher](../oel/d222.py) rises from 0 to 2 on both $2\to5$ and $1\to2\to5$. It earns no ceiling credit.

In general, compare the changes on several inputs. If a weighted sum of width changes is positive and the same sum for every count is nonnegative, some comparison must fail. We found integer weights by [exact pivoting](../oel/d222search.py) on the first 256 starts. This is a standard [linear infeasibility certificate, Theorem L6.1](https://ocw.mit.edu/courses/6-7220j-nonlinear-optimization-spring-2025/mit6_7220_s25_lec06.pdf#page=3). The [Lean theorem](../lean/D222Exclusion.lean) uses only the elementary direction. It checks the scanner and weighted sums, then inducts on the list of terms of **arbitrary length**. It does not trust the search algorithm. Of 30 stride exclusions, 28 cover both strides on 14 machines. Two more cover stride one only.

## What the comparison actually tests

* We supplied the ceiling argument, register choices, additive form, unit costs, ordering and strides. The [enumerator](../oel/d222search.py) picks terms, repetitions and stride. It sees no state table for a target measurement and no block data. The joint registers allow at most 24 states. A method using a new memory, signed adjustments, exceptions or different comparisons lies outside the exclusion.
* Across the two nested budgets the search reached 43,544 and 412,184 proposals in total, stopping at the first proof per task. The last first hit came at proposal 590. Exactly ten candidates survived the small inputs. All ten passed the all-input check. A screen rejection needs just one bad start. An absence of an exclusion is inconclusive.
* Enumeration covers four families. The [D2.13 control](../oel/d213fit.py) fits charges to the scanner state with Z3 and covers five, adding 11502, 23649 and 28940 in one family. It can choose independent digit costs for each state. Its charges can also be expressed by repeating the appropriate state terms. This comparison measures coverage. The solver does not spend one enumeration attempt per assignment. The [D2.17 control](../oel/d217window.py) checks closed width windows of lengths one through four.
* We checked 23 certificates for 13 distinct tables using the [generic ceiling lemmas](../lean/D222Ceiling.lean), the Lean kernel, leanchecker and the standard axiom audit. Lean checks the compiled winning prices and the negative statements about the list language. Python and Wolfram independently test the correspondence between formula names and the compiled prices. This correspondence itself has no general compiler proof.
* The public proof locations and evaluation rule were published before running a method. Everyone designing this test could already see the source proofs. These tasks measure a supplied search language on known questions. There is no claim of novel mathematics, blind generalization or an evolutionary win.

## Decision

Coverage of 10/30 clears the crude 10–90% screen. The more important test is the room for a distinct outcome. Only **9450 and 14252** at stride two, and **14235** at either stride, escaped both controls and the exclusions. The first two are members of [one family](../../lean/SmallMachineAlternatingTail.lean#L177). All three are whole-goal challenges, and each already has a public proof. We do not know whether these four remaining comparisons admit any solution in the language.

**Stop this calibration here.** I would first check exact feasibility of those four comparisons with the full register product. An evolutionary search restricted to adjusting the same counts has no chance to improve coverage on the five literal helper tasks. A better discovery test would let a program change what it remembers and ask whether that repairs an exclusion. Those are proposals for review. No evolution, model trial or reserve access occurred.

## Reproduce

From the lab directory, use the pinned Lean toolchain and Z3 for the full replay. The task list is pinned to its publication digest. The optional source audit compares the current tree with the locations at [ced47bcb](https://github.com/smangano/numlogic/commit/ced47bcb). Future edits can move a line without changing the benchmark.

~~~sh
python3 -B -S d2.py baseline --tasks
python3 -B -S d2.py baseline --audit-sites
python3 -B -S d2.py baseline --lean
python3 -B -S -m unittest discover -s tests -p 'test_d222*.py' -v
WolframKernel -noinit -noprompt -script "$PWD/wolfram/D222BaselineTest.wls"
~~~

With no option the driver reruns both budgets and the controls and compares the archived JSON. Use --json to print fresh output. The notebook reads the saved files locally.
