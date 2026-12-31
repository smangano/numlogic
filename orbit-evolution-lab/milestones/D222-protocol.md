# D2.22a · Can enumeration replace a missing bound?

**Decision before running.** Do [Claude’s first, offline comparison](https://github.com/smangano/numlogic/commit/933ef16c). Publish the list first. No evolution, model calls, reserve, training or new theorem claim. The designers know the proof families and D2.13 results. We want to measure how much space remains for a later comparison. [Task list and source lines](../examples/d2/d222/tasks.json) · [Extractor](../oel/d222tasks.py) · [Roadmap](../D2-DISCOVERY-ROADMAP.md#d222)

## A narrow, reproducible set of proof locations

At [ced47bcb](https://github.com/smangano/numlogic/tree/ced47bcb) take every standalone declaration of the form `theorem cycles[N] : Cycles N :=` (suffix optional, possibly qualified type) or `theorem family : ∀ c ∈ [literal list], Cycles c :=` on one line. Take all top-level `lean/SmallMachine*.lean`, D2.7's three public price submissions, the D2.13 scanner certificates and D2.14's application file. Exclude conditional statements. Expand each literal list. Admit only change-of-state-name families of the [explicitly retired M10 controls](../../orbit-lab/orbitlab/proof_data.py#L10-L14) using [the same family rule](../../orbit-lab/orbitlab/scan.py#L74-L78). No split file or population enumeration. The other matches, 7998 and 29132, receive no trial.

This yields **54 source bindings, 30 distinct tables, 13 families**. Record all locations, count each table once, report coverage by family as well. Group by the most specific applicable obligation, in this order.

1. **Bound.** At an application of `repeat_of_bounded` erase its premise. Five tables require a replacement for the literal intermediate statement that each start has a ceiling valid at every tick.
2. **Certificate.** Four other tables use a checked certificate in a concluding step. Erase that certificate and its machinery. Require an independent ceiling sufficient to recover the conclusion.
3. **Whole goal.** The remaining 21 have other arguments, including family transfers and entry into specific cycles. Seek an alternative proof of repetition through a ceiling. No credit for recovering a period, deadline, original argument or specific helper here.

All three receive only the six rows, the fixed ceiling problem and the same checker. No machine name, helper names, certificates, sorted list of prior proofs or special block map goes into proposal generation. No use of the reference theorem even to infer a bound. Require, for the tick defined by the rows,

$$
\forall x\in\mathbb N\quad\exists B\in\mathbb N\quad\forall t\in\mathbb N,\quad F^t(x)\le B.
$$

A complete hit needs a kernel-checked proof of that statement and its consequence [Cycles](../../lean/SmallMachineBound.lean#L13-L17). Keep the original sources outside the proof environment. The task set is deliberately public. These are normalized replacement challenges, narrower than harvesting every intermediate Lean proof state.

## Freeze the baseline

Order by the number of added unit counts, then by combinations with repetition in the alphabet below, then by stride 1 before 2. Charge one attempt per formula and stride, including duplicates in meaning. Stop a table at its first verified solution. Record first hits through **2,048** and **20,480** attempts per table with a common prefix. These budgets measure proposals, not seconds. No tuning or reruns with a new order.

Start with the number of written bits (zero has none). Each additional term contributes a count or a final Boolean value. The first two terms are `zero` and `one`. Then for each register in order and each of its possible values in ascending order add three terms in order, `zero:r=v`, `one:r=v`, `end:r=v`. Charge the first two at each occurrence of that digit with the register equal to v **before** it. Test the last once after reading the word. Registers start at 0, read low digits first and update simultaneously.

| Register | Meaning | Values |
|---|---|---|
| last | preceding digit | 0, 1 |
| index | number of digits read modulo two | 0, 1 |
| parity | number of ones read modulo two | 0, 1 |
| state | current state of the six-row scanner | 0, 1, 2 |

This is a **supplied** language of positive additive prices, with 29 possible extra terms and at most 24 joint register values. No fitted coefficients in enumeration. It does not force D2.21's two states, low pair, W, scan-until-mismatch or selectivity preference. Nor does it test invention of a new proof strategy.

Reject a price P if any natural input 0 through 255 has $P(F^g x)>P(x)$. On survivors prove nonincrease on all words by the existing M14 product. Use D2.7's independent suffix construction and Lean for every winning price. The maximum price on the first g values bounds the width forever. Keep all attempts accountable by rank and rejection stage. An implementation or proof failure stops the run.

**Room for improvement.** For a missed stride also ask whether a nonnegative combination of those 256 sample inequalities rules out *every* choice of term multiplicities. A positive total width change with every total term change nonnegative suffices. Require explicit integer multipliers checked by summation. A missing obstruction is inconclusive. This is a feasibility diagnostic, never a positive proof. The standard linear principle is the same one behind [D2.13 fee fitting](../oel/d213fit.py).

**Direct controls.** Separately try D2.13 fitting on the scanner's own state at strides 1 and 2 with charges 1–8 and fees 0–8. Try the [D2.17 width window](../lean/D217Window.lean) at lengths 1 through 4. Keep the first success of each and check both in Lean, including the ceiling. These controls can win outside the enumeration budget. The 40338 direct W matcher from [Claude’s review](../../claude/review/checks/oel-d221/direct.py) counts its own inserted digits. Record its first failing comparison for each allowed stride separately. No block information in the benchmark inputs. A payment on insertion does not count as a ceiling.

**Stop after this pass.** Treat ≤10% or ≥90% of all distinct tasks solved at the larger budget as a poor comparison. Independently check whether the apparent headroom is real. If no misses remain outside the direct controls and certified language exclusions, do not run evolution in this language. Otherwise identify which families could separate the methods before deciding. A trial on different families, an evolving search or a language change is a separate decision.

## Prior work and limits

[Sivaraman et al., §5.1, pp. 143:14–15 and §§5.3–5.4](https://cseweb.ucsd.edu/~lerner/papers/lfind-oopsla2022.pdf#page=14) used Coq proof locations where people applied or rewrote with a helper. Of 222 locations, 117 had automatic proofs of helper and goal and another 33 had a highly ranked candidate. Their [implementation](https://github.com/AishwaryaSivaraman/lemmafinder/blob/15641cc6436a2a73c9e7ea680f4c07a2805cb50b/app/lfind_main.ml#L188-L236) separates testing conjectures and synthesis. Their goal context, grammar and success criteria differ from ours. We count only checked replacements. [Filiot, Gentilini and Raskin, Theorem 4.3, p. 15](https://arxiv.org/pdf/1111.0862#page=15) covers inclusion for finite-word sum automata with a deterministic right side in polynomial time. It can check a comparison with suitable domain and ending conventions. It does not select the measurement. [D2.13](D213-ingredients.md) already solved five of six familiar tables using fitted prices, and [D2.21](D221-depth.md) showed why a correct measurement alone earns no credit. The gap is a calibrated public task list with independently proved ceilings, not a new technique for proving boundedness.
