# D2.18 · Which ideas did a proof use?

[Notebook](../wolfram/D218Credit.nb) · [Public report](../examples/d2/d218.json) · [Language through D2.17](D217-language.md) · [Earlier proof of 40338](../../notes/40338-termination.md)

**OEL can now check the central induction of the 40338 proof.** Its author supplies the measurements, the blocks, their interaction and the induction. Two mathematical obligations remain in the submission. A separate Lean check uses the existing library to discharge both. This is a translation of known mathematics. It tests expressiveness and attribution. It gives no evidence that a search procedure can invent the proof.

## Three distinct questions

A solver may already prove the target. A proof may contain a useful idea without using it. A proof may use a lemma that one arithmetic tactic can prove. [Claude's review](https://github.com/smangano/numlogic/commit/be80613b) separates these cases.

| Hand submission | Result in OEL | Attached plan alone | Lemmas used / submitted | Reproved by arithmetic |
|---|---|---|---:|---:|
| 315, combine adjacent prices | proved | proved | 3 / 3 | 0 |
| Same proof plus a true lemma named `discovery` | proved | proved | 3 / 4 | 0 |
| Clock, with a step made explicit | proved | none | 3 / 3 | 1 |
| 40338, entry and induction | partial | none | 74 / 74 | 0 |

The [worker](../oel/d218.py) records three fields on a checked proof program.

1. **Plan.** Replay the submitted `using` plan alone in a fresh worker, with its own full limit. Check that a completed replay uses identical evidence. The 315 proof adds no solved table over that plan. There may still be a reusable argument in it. *None* means no attached plan. This does not rule out another solver.
2. **Dependencies.** Starting from the theorem Lean accepted, follow constants in types and proof bodies transitively, including compiler-generated auxiliaries. Intersect that set with submitted names. The proof on 315 never uses `discovery`. The separate `uses` links in the notebook show direct references in the submitted text. The two tests can differ.
3. **Replacements.** For each reached lemma, try the arithmetic core of Lean's `omega` on its full type with the original parameters and hypotheses. Kernel-check each successful replacement, reject circular dependencies and audit axioms. In the clock proof, `weaken` goes from $i+1\le m$ to $i\le m$. Lean uses this lemma and arithmetic reproves it. A miss concerns this one tactic. A limit gives `resource`. Neither outcome establishes necessity. The test replaces a proof body, not the insight needed to state its lemma.

The [audit](../lean/D218Audit.lean) follows the traversal in [Lean 4.29.0, CollectAxioms.lean, lines 23–41](https://github.com/leanprover/lean4/blob/v4.29.0/src/Lean/Util/CollectAxioms.lean#L23-L41) and the [omega frontend, lines 671–693](https://github.com/leanprover/lean4/blob/v4.29.0/src/Lean/Elab/Tactic/Omega/Frontend.lean#L671-L693). The audit module runs after replay. A proposal cannot call it.

## How the proof works on 40338

The [entry argument](../oel/d218entry.py) starts with the six rows. Every input eventually reaches zero or one of two residues. Values $4u+2$ and $4u+1$ have phases 0 and 1 respectively. One tick swaps the phase. The upper word $u$ still changes.

The [proposal](../oel/d218phase.py) builds two measurements of that word. The **defect count** starts a counter at the phase. A one flips it. A zero charges its current value and sets it to one. The **height** is the first zero in positions $j$ where phase plus $j$ is odd, counting positions from zero at the low end. The height measurement can see the padding above a word. The defect count stops at the last actual bit.

Take the start 65 in the notebook. Its upper word is 16, or binary 10000. Starting in phase 1, each of the four low zeros contributes one. Across the first four values 65, 162, 213, 238, the counts are 4, 2, 0, 0. The height goes from 6 to 7 on the last step. Neither number has to decrease strictly at every tick.

Two facts are supplied **only in the external check**.

- **Wait.** From every phased value, an orbit eventually reaches a short ending or exposes a removable V or W block.
- **Bounded height.** For each phased starting value there is a finite ceiling on height over its entire forward orbit, keeping all blocks in place. The ceiling can depend on the starting value.

Here is how the program uses them. Start with a ceiling $a$ on defects and a ceiling $m$ on all future heights. Wait for the event. The program proves the intervening ticks cannot increase the defect count. Short endings return after four ticks. For a block, it proves that removing the block commutes with every subsequent tick.

| Block removed | Effect | Induction available |
|---|---|---|
| V | One fewer defect | Restart with a smaller $a$ and obtain a new height ceiling for the shorter word. |
| W | Same defects, every future height three lower | Keep $a$ and replace $m$ by $m-3$. |

The W case is why a bound on a **whole future** matters. For instance, restoring W to 65 gives 526. At every tick the restored orbit's height exceeds that of the shorter orbit by three. At the instant a W is present, $m$ is at least three. Even an arbitrarily long plateau in defects is covered by the inner induction. This expresses the [existing minimum-defect argument](../../lean/SmallMachine40338Termination.lean) as two nested natural-number inductions. The per-seed conclusion is a four-tick return, sufficient for the host's exact repetition goal. No assertion about the least period is needed.

**Independent check of the boundary.** The proposal sees the general scanner, the task and a generic fold. Its final theorem has type `pending → D216.Target`. The [external adapter](../lean/D218Correspondence.lean) checks the packing of V and W and equality of the folded height with the first frozen zero, including empty upper words. It proves the exact premise using [first_event](../../lean/SmallMachine40338Wait.lean#L214) and [height_bounded](../../lean/SmallMachine40338Bound.lean#L193), then applies the submitted theorem. The [external replay](../oel/d218replay.py) rebuilds the public dependencies through the bound, without importing the termination or classification modules. The combined proof passes kernel replay and the standard axiom audit. OEL retains the conditional verdict.

## Language additions

The `credit` command takes the D2.17 proof format with a fixed host task. The [compiler](../oel/d217lang.py) also supports the following operations.

- `fold(step,start,x)` folds the canonical binary digits. At zero the result is `start`. For a positive input, it is `step(x%2,fold(step,start,x//2))`. Use `foldZero(step,start)` and `foldStep(step,start,x,pos)` for rewrites. The [Lean definition](../lean/D218Fold.lean) supports a function as the accumulator. In the defect proof the tail is a function giving the cost at either incoming state. For a bit $b$ and state $k$ the proposed step is `k*(1-b)+tail(1-k*b)`. The proof language supplies no built-in defect or height rule.
- `["obtain",["x","hx"],"witness"]` unpacks a constructor. `["split","choice","h",left,right]` gives each alternative its own scope. `Fin.ext` and `Nat.le_succ` are available. `False.elim` now works with the expression parser's Boolean literal.
- Optional `assuming` supplies a proposition such as `"wait & boundH"`. It becomes an explicit premise on the final theorem. Even assuming the goal itself, or falsehood, earns at most `partial`. A failed obligation remains a rejection. A conditional result must never count as solved coverage.
- D2.18 removes the 24-declaration ceiling. It keeps the 24-parameter cap, 4,096 structural units, 64 KiB proof, 128 KiB packet, expression and nesting limits and 120-second worker limit. The original draft took 4,121 units under a temporary development allowance. Its dependency audit identified three unused lemmas. Removing them brought the replay to **4,039 units**, 25 definitions and 74 lemmas. The published worker uses the original budget. The old `proofs` command retains its declaration cap.

## Reproduce

Run from `orbit-evolution-lab` with the repository's pinned Lean toolchain and Z3.

```sh
python3 -B -S d2.py credit --check examples/d2/d218.json
python3 -B -S -m oel.d218replay
python3 -B -S -m unittest discover -s tests -p 'test_d218*.py'
WolframKernel -noinit -noprompt -script "$PWD/wolfram/D218CreditTest.wls"
```

For an individual plan comparison, run the following command.

```sh
python3 -B -S d2.py credit --task examples/d2/d217-inputs/315.json --proposal examples/d2/d217-inputs/bridge.json
```

The [notebook](../wolfram/D218Credit.nb) uses the bundled report and local arithmetic. See the [walkthrough](../wolfram/README.md). The public controls include a deliberately unused lemma and a used but replaceable one. Tests also corrupt the defect counter and try to drop the premise.

**Stopping point.** The experiment tests whether a known proof can be expressed, checked and separated from the work of an attached solver. It stops before any model trial or reserve use. A stronger discovery test would hide the intermediate statements, then test whether the proposer generates a useful one and whether it transfers to a different task under matched budgets.
