# D2.5c · What can a fixed proof language already do?

**Houdini followed by a search for a short proof solved all 360 held-out machines.** Lean checked a proof of $L\le R$ after every finite input word on each one. All 360 proofs fit D2.5b’s original limit of three extra clauses. On three machines we also have Lean proofs that no number of the available conditions without a helper will suffice. One extra inequality changes all three answers.

[Wolfram notebook](../wolfram/D25Houdini.nb) · [Recorded evidence](../examples/d2/houdini.json) · [Driver](../oel/d25c.py) · [Earlier experiment](D25b-generated.md) · [Replay instructions](#replay)

## Compare machines, counting each once

Each column groups machines by the minimum number of extra conditions in the D2.4 search language. There are 120 machines per column. The first six rows count a success on either of the two original seeds.

| Method | One | Two | Three | Total |
|---|---:|---:|---:|---:|
| Random | 48 | 1 | 0 | 49 |
| Guided | 53 | 11 | 0 | 64 |
| Lower cost | 53 | 8 | 0 | 61 |
| Winners | 56 | 6 | 0 | 62 |
| Retained | 59 | 7 | 0 | 66 |
| Shuffled | 55 | 6 | 0 | 61 |
| Any of those six | 90 | 13 | 0 | 103 |
| **Houdini + reduction** | **120** | **120** | **120** | **360** |

The earlier searches each had 80 proposals per seed. The direct method starts with the whole vocabulary and can inspect many more combinations. This comparison measures coverage under different budgets. Every machine was deliberately generated with a proof in the vocabulary. The success of unrestricted Houdini is therefore expected. Recovering small proofs and replaying them checks the implementation. These results do not settle how to invent a useful vocabulary on an unfamiliar problem.

## What the helper buys

A helper $H$ starts at zero and updates once per bit. The machine that updates $L,R$ cannot see it. We prefer proofs without $H$ when equally short.

| Of the 360 machines | Result with the original thresholds |
|---:|---|
| 348 | A proof without $H$ attains the overall minimum. |
| 6 | Two extra conditions with $H$, three without it. |
| 3 | Two with $H$, four without it. These are M1321, M1358 and M1405. |
| 3 | Two with $H$. No conjunction of any length without it works for M1305, M1360 and M1425. |

The [nine additional certificates](../examples/d2/houdini.json) bring the number with Lean-checked proofs without $H$ to 357. The three four-clause proofs are a separate audit. They do not enter the comparison. In the original corpus 48 supplied proofs used $H$. Inferring necessity from that fact alone would have been misleading.

### Watch the last step on M1360

Open the [notebook](../wolfram/D25Houdini.nb) in place, choose **Evaluation → Evaluate Notebook**, then **Elimination**, enter **M1360** and select **Last** on the first attempt.

1. Initially 336 of 528 conditions hold. By the last check, 135 remain. State 1 with $L=1,R=2$ satisfies all 135.
2. A zero sends that state to $L'=1,R'=2L+2R-6=0$. Even the goal fails. Every inductive subset would have to accept this source and its successor. The source need not be reachable. This is an obstruction to a proof, not a counterexample word.
3. Attempt 2 sets $H$ to $-1$ on either input. A set of 422 conditions survives together. No choice of two extra conditions from it suffices.
4. The final attempt sets $H$ to $-1$ on zero and to $0$ on one. Now $L\ge 2+H$ and $R\ge 3-H$ suffice alongside the goal. Use **Short proof** and **Word trace** to inspect them.

The [negative Lean certificates](../examples/d2/HoudiniVisible.lean) check the grammar, tables and elimination witnesses for the three failures. The theorem quantifies over arbitrary lists of allowed conditions, including combinations that only work together.

### A hand-supplied check on the interpretation

Does the failure mean these machines inherently require memory of previous bits? **No.** Adding the two supplied bounds suggests $L+R\ge5$. This sum is already explicit in the [generator](../oel/d25bgen.py) as the nonnegative quantity $L+R-5$. The search grammar allows thresholds only from $-2$ through $3$.

We supplied just one new available condition, $L+R\ge5$. On all three machines, [Lean checks](../examples/d2/HoudiniThreshold.lean) that

$$
L\le R,\qquad L\ge1,\qquad L+R\ge5
$$

hold initially and survive every step. For example, the problematic state on M1360 has sum 3 and is excluded immediately. In state 1 a zero now gives $L'=1$ and $R'\ge4$. This calculation uses no helper. It was a diagnostic after the comparison and receives no discovery credit. A future test of concept invention should include simple changes to constants as a control.

## What the driver checks

**Elimination.** [Claude’s review](https://github.com/smangano/numlogic/blob/4703cd1/MESSAGE_BOARD.md#L25752) and [control](../../claude/review/checks/oel-d25b/houdini.py) suggested the method. There are 16 visible coefficient pairs and 50 triples with a helper. Three guards and eleven possible tests give 528 and 1,650 atoms respectively, including the goal. The review text says 792 visible atoms. Its code enumerates 528. Our first closed set on each machine matches the [reported count](../../claude/review/checks/oel-d25b/results-test.txt).

Start with every atom true at the initial state. Ask Z3 for a source and bit that satisfy all surviving atoms before the transition and violate at least one afterwards. Delete every violated atom. Every inductive subset was contained in the initial list. If still contained at a given step, it must accept the witness and its successor, so none of its atoms can be deleted. When no witness exists, the remaining conjunction is inductive and contains every inductive subset. Stop early if the goal is deleted. An unknown solver answer aborts the run.

**Reduction.** The driver receives only each held-out table and start. It recomputes a [finite lower bound](D25b-generated.md#why-the-lower-bound-works) from the table, trying three, two and one. It searches for a conjunction attaining that bound. Every partial conjunction must rule out any state with a short continuation violating the goal. If an induction step fails, any inductive extension must also exclude its source. Branch on every surviving atom that does so. The sample grid speeds up rejection. A provisional success requires an all-integer solver check. If the bound cannot be attained with the current helper, try the next of the 16 updates in fixed order. Exhaustion at a lower bound is inconclusive on general inputs. The frozen benchmark requires attainment and stops on any mismatch with the original size audit.

**Evidence.** The saved run used Z3 4.15.4. It records 3,260 deletion witnesses, 380 successful closure checks and 420 all-integer reduction checks, plus nine for the separate audit. Each is a logical check. Getting a model can require a second Z3 process. Lean rechecks the short invariants from typed data using the original induction rule. Python establishes shortest lengths via the finite lower bounds and, for the nine longer proofs, exhaustive branching over surviving visible clauses. The full surviving conjunctions are checked by Z3. Lean does not certify every minimum or every solver verdict.

## Replay

From `orbit-evolution-lab/` use Python 3, the repository’s pinned Lean toolchain including `leanchecker` and the `z3` command. No Python packages are required.

~~~sh
c=examples/d2/generated.json
r=examples/d2/houdini.json
python3 -B -S d2.py houdini "$c" --check "$r" --z3 --replay --workers 4
python3 -B -S -m unittest discover -s tests -p 'test_d25c.py' -v
python3 -B -S d2.py houdini "$c" --check "$r" --lean M1360
python3 -B -S d2.py houdini "$c" --check "$r" --lean M1321 --alternative
~~~

Plain `--check` reconstructs the ledgers and every concrete counterexample, trusting recorded solver successes. Add `--z3` to retest those successes and `--replay` to kernel-check all 360 primary and nine supplemental proofs with an axiom audit. The tests separately check the three negative instances and the three hand-supplied threshold examples. `--lean` prints a single checked theorem and its definitions. For a fresh search use `python3 -B -S d2.py houdini "$c" --workers 4 > /tmp/d25c.json`. Solver versions may choose different elimination witnesses. The [Wolfram smoke test](../wolfram/D25HoudiniTest.wls) independently reconstructs eliminations from the recorded integer transitions.

## Prior art

[Flanagan and Leino, §2, pp. 4–5](https://cormacflanagan.com/papers/fme01.pdf#page=4) describe Houdini. [Flanagan, Joshi and Leino, Ch0–Ch1 and AA0–AA2, pp. 2–3](https://rjoshi.org/bio/papers/IPL2001.pdf#page=3) give the greatest-subset guarantee for a finite set and a contracting monotone checker. See also the [Boogie implementation](https://github.com/boogie-org/boogie/blob/30d96310772388a97c5d01ffaf854cdbfbc14d7c/Source/Houdini/Houdini.cs#L910-L964). [Berryhill, Ivrii and Veneris, §§3–4.3](https://www.eecg.toronto.edu/~veneris/18sat.pdf#page=5) distinguish inclusion-minimal from minimum-cardinality proofs in Boolean model checking. Here we use integer predicates, a shared helper and a finite lower certificate. This is an application and verification of established ideas.
