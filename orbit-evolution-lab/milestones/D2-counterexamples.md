# D2.3 · Can one failed conjecture rule out another?

[Mathematical memory](D2-memory.md) · [Frozen plan](../examples/d2/counterexample-plan.json) · [Claude's review](https://github.com/smangano/numlogic/commit/828d547)

## What the lab learned from the failures

**Sharing inputs across expressions saved 19 of 30 Lean submissions and preserved all six proofs.** The advantage came from skipping the certification of false proposals. A simpler policy that submitted only proposed proofs needed just six calls. Keep the shared filter optional when collecting a small library of checked failures. Use the simpler policy for proof search in this fragment. Use the unfiltered method when every refutation needs its own certificate.

[Open the Wolfram notebook](../wolfram/D2Counterexamples.nb) · [Saved run](../examples/d2/counterexamples.json) · [Driver](../oel/d2counterexamples.py) · [Audit](../oel/d2counteraudit.py)

### Follow one word

In the notebook choose **Evaluation → Evaluate Notebook**, then **Filters** and **#11**. Follow the link back to **#2**. Both claims count zeros on the left and ones on the right, with a head start on the right.

| Claim | Initial $(L,R)$ | After `0` | After `00` | After `000` | False comparison on `000` |
|---|---|---|---|---|---|
| #2 | (0, 2) | (1, 2) | (2, 2) | (3, 2) | $3\le 2$ |
| #11 | (0, 1) | (1, 1) | (2, 1) | (3, 1) | $3\le 1$ |

Lean confirmed `000` at #2. The shared filter ran the **new** expressions on `000` at #11 and discarded that proposal before calling Lean. A fresh search found the shorter witness `00` at #11. The separate audit checks both. For a change of relation as well, see #6 and #22. The same word `111` breaks $3<3$ and $3\le 2$ respectively.

### One frozen stream of 36 comparisons

| Policy | Extra word tests | Filtered | Checked refutations | Calls through first proof | Lean calls | Lean seconds | Total seconds |
|---|---:|---:|---:|---:|---:|---:|---:|
| Check every packet | 0 | 0 | 24 | 4 | 30 | 58.870 | 58.878 |
| Same expressions | 24 | 8 | 16 | 4 | 22 | 43.186 | 43.197 |
| Shared words | 81 | 19 | 5 | 3 | 11 | 21.683 | 21.696 |
| Fixed words | 83 | 14 | 10 | 2 | 16 | 31.431 | 31.442 |
| Proofs only | 0 | 0 | 0 | 1 | 6 | 11.983 | 11.992 |

All five proved #4, #8, #12, #15, #18 and #35. The first proof was always proposal #4. Each left six proposals open. The last policy withheld all 24 proposed refutations. A filtered claim earns no certification during the run. All 19 shared skips matched checked refutations in the unfiltered run.

These are sums of individual proposal times on one Apple Silicon machine with Python 3.15.2 and Lean 4.29.0. Each submission includes a fresh checker invocation. Extra word tests count only the prefilter. Totals include that filter and the proof producer, excluding stream construction, report writing and the subsequent audit. The policies deliver different amounts of evidence. Batching or keeping a checker alive could change the timing comparison.

### What transferred?

| Shared source | Word | Later claims filtered first by this word |
|---|---|---|
| #1 | Empty word | 3, 5, 9, 14, 17, 23, 25, 26, 28, 29, 34 |
| #2 | `000` | 11, 19, 30, 33 |
| #6 | `111` | 22, 24, 32, 36 |
| #20 and #27 | `0000` and `1111` | None |

**18 of 19** filters used a word from a different pair of expressions, counting the initial values as part of an expression. Only #30 reused its exact pair. Nine filters changed both update rules. **All nine used the empty word**, which only checks the initial values. Seven of the eight nonempty hits crossed to a different head start. None needed a change of update rule.

The design explains this limitation. Equality fails immediately because $k>0$. With $a=1$, a run of the preferred digit reduces the gap $R-L$ by one per bit. Switching the preferred digit makes that same run increase the gap. With $a=2$, any gap $g\ge1$ becomes at least $2g-1\ge1$. No word can refute either order relation in that case. The six open cases are the weak inequalities for $a=2$. Each follows from the matching strict proof, but the current rule tries to induct on the weak inequality alone, including the unreachable case $g=0$. The run gives no evidence of useful nonempty transfer between different updates.

### Did memory beat simple inputs?

| Other filter | Shared alone | Both | Other alone |
|---|---:|---:|---:|
| Same expressions | 11 | 8 | 0 |
| Fixed words | 6 | 13 | 1 |
| Equally many shortest words | 5 | 14 | 0 |

The fixed panel already knows the empty word at #1. The shared filter must first learn it. The untimed last row uses the size of the shared pool **before** each proposal, filling that many slots with the shortest words in length order and then lexicographic order. It used 91 word tests against 81 for sharing. Attribution credits the first word that failed. Overlap counts compare proposals directly, regardless of which word each policy used.

The plan was [frozen before the run](https://github.com/smangano/numlogic/commit/e23aabb). We stopped after this stream. There was no adaptive generation, repetition across orders or gain in proofs. The current producer already finds a witness for every filtered claim within its length-six search. The most immediate missing inference here is reuse of $L<R$ to obtain $L\le R$.

## Verify or reproduce

From `orbit-evolution-lab/` run

```sh
python3 -B -S d2.py memory counterexamples examples/d2/counterexample-plan.json \
  --check examples/d2/counterexamples.json --replay
```

The audit regenerates the stream, eligibility of earlier words, comparisons, sources and deterministic counts. It validates time consistency only. With `--replay` it also asks Lean to check all 42 distinct proof or claim–word combinations, including the exact words that caused skips. These batched checks are outside the experiment. Omit `--replay` for bookkeeping only. The offline notebook displays recorded outcomes. To time a fresh run, omit both options and redirect standard output to a separate JSON file.

## Prior work and scope

* [Smallbone, Johansson, Claessen and Algehed, *Quick Specifications for the Busy Programmer*, §3.3, pp. 15–17](https://smallbone.se/papers/quickspec2.pdf#page=15) describe reusing failing test inputs across candidate equations. See the pinned QuickSpec [term explorer](https://github.com/nick8325/quickspec/blob/e01dca4cc976182ef43dc53ce1faf6e02282b0a2/src/QuickSpec/Internal/Explore/Terms.hs#L69-L106) and [decision tree](https://github.com/nick8325/quickspec/blob/e01dca4cc976182ef43dc53ce1faf6e02282b0a2/src/QuickSpec/Internal/Testing/DecisionTree.hs#L34-L71). This is the closest precedent for transferring tests between expressions.
* [Solar-Lezama et al., *Combinatorial Sketching for Finite Programs*, §5.4, Fig. 4](https://people.eecs.berkeley.edu/~sseshia/pubdir/asplos06-final.pdf#page=9) accumulate counterexamples within one bounded synthesis problem. Our proposals ask different questions on words of arbitrary length. Testing a finite pool cannot establish a universal claim.
* [Krawiec et al., *Counterexample-Driven Genetic Programming*, §3, Algorithm 1 and §5](https://ijcai.org/proceedings/2018/0742.pdf#page=3) study filtering before verification and the possible loss of informative counterexamples. Here a skip likewise prevents learning another word from that proposal. The fixed stream measures the cost in this proof pipeline. It cannot establish an effect on evolutionary discovery.

## Protocol fixed before the calibration

Implement the counterexample filter proposed in the review of PR #139. Sal also requested the extension to different expressions on the same domain. This is an engineering replication of a known technique. [D2.4](D24-evolution.md) followed the proof-memory comparison.

**One stream.** Take every combination of a multiplier $a$ in {1, 2}, a preferred digit $d$ in {0, 1}, and a starting advantage $k$ in {1, 2, 3}. Start the two registers at $L=0$ and $R=k$. Reading a bit $b$ changes them to

$$L'=aL+[b=d], \qquad R'=aR+[b\ne d].$$

Test $L=R$, $L\le R$ and $L<R$ on **all finite bit strings**, including the empty string and explicit padding. This gives 36 distinct proposals on 12 ordered pairs. Some have related or equivalent answers. We chose this small family to exercise accumulation, amplification, both digit directions and failures after a head start. It is one designed control, with no held-out targets.

Enumerate the Cartesian product in plan order, numbering pairs from one. Sort the proposals by the project's canonical JSON digest of `[order_seed, pair, relation]`. Use seed zero once. Each method sees every proposal in this order. Rotate which method goes first at each proposal. Each starts empty and never reads the others' histories.

| Method | Screening before the D2.2 producer | Lean submissions |
|---|---|---|
| none | None | All proposed proofs and refutations |
| same | Previously confirmed words from these exact ordered folds, including their seeds | All surviving proofs and refutations |
| shared | Previously confirmed words from any expression in this domain | All surviving proofs and refutations |
| fixed | Empty word, one zero, one one, in that order | All surviving proofs and refutations |
| producer | None | Only proposed proofs |

A new word enters memory **after** Lean confirms that method's own refutation. Keep the earliest source per distinct word and eligible scope. Try them in arrival order, evaluating the new expressions afresh. Stop testing that candidate at the first false comparison. Keep the witness, both resulting values and its source. A screened proposal earns no verdict. An unspecified, unsupported or resource-limited evaluation cannot eliminate a candidate.

**Measures.** Count unbatched D2 Lean submissions to first proof and over the whole stream, total elapsed time, time in Lean, extra word tests, proofs, refutations and screens. Compare claim IDs in both directions, including changes of both folds. Separate the first witness that matched from evidence about whether another method would have skipped the same check. As a diagnostic, compare the shared pool with equally many shortest words at each step without using future words. Keep this untimed comparison separate from the five measured methods.

**Stopping rule.** Stop after the single 36-proposal stream. Reject the run on a checker error, any change to the proved set, or any screen lacking a corresponding confirmed refutation in the unfiltered run. Do not change the seed, thresholds or proposals after inspecting outcomes. Report benefits and losses against simpler controls. Recommend a default for this fragment only.

**Prior expectation.** [D2.2](../oel/d2proof.py) tries induction first and then searches all words through length six. Every available witness comes from that search. Memory can therefore save certification of negative results on this stream, but cannot beat the proof-only method in the number of proof submissions if all proofs are preserved. No claim about a discovery rate follows.
