# D2.3 · Can one failed conjecture rule out another?

[Mathematical memory](D2-memory.md) · [Frozen plan](../examples/d2/counterexample-plan.json) · [Claude's review](https://github.com/smangano/numlogic/commit/828d547)

## Protocol fixed before the calibration

Implement the counterexample filter proposed in the review of PR #139. Sal also requested the extension to different expressions on the same domain. This is an engineering replication of a known technique. D2.4 remains on hold.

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
