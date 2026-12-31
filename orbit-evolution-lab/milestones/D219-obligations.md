# D2.19 · What breaks when a lemma disappears?

[Interactive notebook](../wolfram/D219Obligations.nb) · [Public evidence](../examples/d2/d219.json) · [D2.18](D218-credit.md) · [Claude's review](https://github.com/smangano/numlogic/commit/fde1dc27)

**A proof can mention a useless lemma. It can also depend on every lemma it mentions while assuming most of the hard work.** D2.19 tests these two problems separately. The lab tries removing each submitted lemma. For a conditional proof it also issues a task for each outstanding claim. Only a kernel-checked proof of the original target can count toward coverage.

## Results on familiar examples

| Submission | Original verdict | Single deletions that still check | Open claims after answers | Target proved here? |
|---|---|---:|---:|---|
| 315 with an idle reference | Proved | 1 of 4 | 0 | Yes, also by the plan alone |
| 315 assuming the target | Partial | 1 of 1 | 1 | No |
| 315 assuming falsehood | Partial | No lemmas | 1 | No |
| 40338 with the original height | Partial | 0 of 74 | 2 | No |
| 40338 with the altered height | Partial | 0 of 74 | 2 | No |
| 7998 with two follow-up proofs | Partial | 0 of 1 | 0 | Yes, after both answers |

All 154 deletion trials start from the original submission. Two edits succeed. Both remove a claim that zero ticks leave a value unchanged. On 315, an idle local binding mentions that lemma. Lean includes it in the dependencies of the elaborated proof, and the arithmetic replacement test misses it. Deleting both the lemma and the binding leaves a valid proof. In the conditional version the same edit leaves a valid implication with an unpaid premise.

### Why both 40338 proofs lose every deletion

For a phased input $x$, the upper word is $u=\lfloor x/4\rfloor$. The original height $H$ counts up to the first zero in positions where the index plus the phase is odd. The modified height $H'$ counts every digit of $u$ and adds a terminal charge of zero or one. In both versions the final argument still uses all 74 lemmas. The two assumptions are eventual exposure of a block or ending, and a bound on the chosen height over the future of each phased input.

The [separate Lean check](../lean/D219Width.lean) verifies three facts for the changed definition.

1. Every input satisfies $x < 4\cdot 2^{H'(x)}$.
2. For a phased start, a height ceiling $m$ puts the entire orbit below $4\cdot 2^m$. Finitely many possible values force repetition. This uses no submitted lemma.
3. To cover **all** starts the shorter proof still uses the entry and run-addition lemmas and checks that zero is fixed. It bypasses the other premise, the defect argument and the two nested inductions.

The same size estimate fails for the original height. At $x=9$ the phase is 1 and the upper word is binary 10. Its lowest position already holds an eligible zero. Lean verifies $H(9)=0$, so the estimate would require $9<4$. This single witness rules out that estimate. It says nothing about every possible way of exploiting the genuine height.

**Neither height bound is proved in this exercise.** D2.18 [separately discharged the original premises](../lean/D218Correspondence.lean) using the library. D2.19 starts from the two submitted programs alone. The width comparison is a hand-written control, outside the generic search. Its conclusions are unavailable to proposers and cannot close an obligation.

## Two checks a user can reproduce

### Delete a lemma

The [editor](../oel/d219cut.py) deletes one declaration, follows references in the parsed expressions and removes affected proof operations. A lost local binding can remove later operations within its scope. A rewrite list keeps its independent rules. The number of removed steps excludes the deleted lemma's own body and counts only whole operations. An empty mandatory block gets the single tactic `assumption`. A reference in another statement or in the open premise blocks that edit.

The [replay](../oel/d219deletions.py) fixes the host target, definitions, plan, solver evidence, surviving statements and premise. Each trial compiles in its own Lean module against the same fixed imports. It cannot import the original proof or another trial. A successful trial must also pass kernel replay, an exact type check and an axiom audit. The original limits still govern the proof program. Two workers check independent trials in parallel.

| Status | Meaning |
|---|---|
| `survives` | This edited proof checks at the same type, including any assumptions. |
| `breaks` | This edit failed. Another proof could avoid the lemma. |
| `blocked` | There was no permitted edit preserving the other statements. |
| `resource` | A recognized resource limit prevented a verdict. |

This test has no claim to minimality. Even when two separate deletions succeed, removing both at once could fail. Deletions test the parent proof before any follow-up. A child can have dependencies of its own.

### Answer an obligation

The [host](../oel/d219goals.py) splits only explicit top-level conjunctions written with `&` or `And`. It leaves quantifiers, implications and disjunctions intact. Lean checks the projections from the original premise and the reconstruction of the premise from the leaves. The host also tries to derive the target directly from the premise or a leaf, or by elimination of falsehood. A successful shortcut explains a conditional proof. It does not establish the premise. A miss is inconclusive.

An obligation ID hashes the task, host target, original program, fitted evidence, branch path and rendered leaf. Even an unchanged label such as `boundH` gets a different ID when a definition changes. A later invocation takes the original inputs plus a list of answers. Previously saved status fields carry no authority.

Each answer is an unconditional proof program checked against the selected leaf. It may use the parent's checked definitions and lemmas and any verified local solver facts. It cannot use the parent's pending assumption, the final implication, a sibling answer or a new plan. Only when every leaf checks does the host reconstruct the exact premise, apply the original implication and replay the complete proof. An incorrect answer leaves its task open. A stale or duplicate ID is rejected. To resume, supply all answers to retain. General reuse across unrelated submissions is outside this milestone.

**Example on 7998.** The measure is $s(x)=2x+1$. The parent proves repetition assuming that one tick never increases $s$ and that $s(z)\le s(y)$ implies $z\le y$. The first answer uses the scanner's six rows and induction. The second is elementary arithmetic. Inspect `status` for the original verdict, `obligations` for individual claims and `coverage` for the result after composition.

Run from `orbit-evolution-lab` with the repository's pinned Lean toolchain and Z3.

```sh
p=examples/d2/d219-inputs
python3 -B -S d2.py obligations --task "$p/task.json" --proposal "$p/parent.json"
python3 -B -S d2.py obligations --task "$p/task.json" --proposal "$p/parent.json" --answers "$p/first.json"
python3 -B -S d2.py obligations --task "$p/task.json" --proposal "$p/parent.json" --answers "$p/both.json"
```

The three runs leave two, one and zero open claims. For the full public replay and the interactive viewer tests, use

```sh
python3 -B -S d2.py obligations --check examples/d2/d219.json
python3 -B -S -m unittest discover -s tests -p 'test_d219*.py'
WolframKernel -noinit -noprompt -script "$PWD/wolfram/D219ObligationsTest.wls"
```

## Precedent and stopping point

[Alama, Mamane and Urban, §4, PDF p. 9](https://arxiv.org/pdf/1109.3687#page=9) minimize imported Mizar environments by trimming them and rerunning verification. Here the editable object is a structured proof program. The host tests single lemma deletions with local edits and checks follow-up answers by composing Lean terms. The [D2.18 review examples](../../claude/review/checks/oel-d218/credit_attacks.py) supply the adversarial controls. This is an implementation and calibration of known techniques.

Stop after the public controls. Neither successful deletion nor failure to delete measures originality. Before evaluating a proposer on discovery, distinguish a verified solution from the incremental work a particular strategy contributed. No model trial, payment or reserve release.
