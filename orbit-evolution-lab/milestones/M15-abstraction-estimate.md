# What would it take for programs to choose the graph?

[Results](M15-results.md) · [Claude’s review](https://github.com/smangano/numlogic/blob/1e431e9/MESSAGE_BOARD.md#L23844-L23860) · [Review of this estimate requested](https://github.com/smangano/numlogic/commit/78956d8) · [Prior art](../../PRIOR_ART.md#checking-a-submitted-graph-and-protecting-random-entrants)

**Update, 28 December 2026.** The [one-tick checkpoint](M15-coverage.md) passed on a known restriction for 1494. The estimates below describe the original proposal. The full 13814 comparison and protected population remain on hold.

**Estimate only.** Allow **17–29 engineer-days** for a first end-to-end comparison on 13814, including a protected random population. I would commit only the first 3–5 of those days initially. The risk is whether Lean can check the connection between a proposed graph and arbitrarily long words at a practical cost. Adding candidate generation before testing that connection would leave the most expensive uncertainty unresolved.

These are planning ranges for one engineer familiar with this repository, Python and Lean. They include tests, review fixes and the Wolfram view. They exclude waiting for external review, long population runs and the time to discover new mathematics. They are estimates of effort, not a promise about elapsed time or AI token use. No new trial or milestone is enabled.

## What moves from the checker to the program?

The old checker already knew the 120 relevant transitions. Its least prices are a direct calculation. In the proposed trial the program must describe which words to group together and which transitions are possible.

| Supplied for the first comparison | Submitted and checked afresh |
|---|---|
| Actual word scanner, permanent blocks, defect counter and the existing marked position $h$ | A finite set of states and a total reader mapping a phase, a word and a fixed tail bit to a state |
| The existing proof that each orbit eventually reaches and stays in a small region | A finite graph of allowed transitions, including an upper bound on the signed change in $h$ for each edge |
| Generic induction, persistence and [removal argument](../../lean/M15Removal.lean#L22-L34) | A coverage certificate and nonnegative prices. A standard solver can compute prices once the graph is chosen. |

For example, a program could group two words because the reader finishes in the same state. If one word makes the height rise and the other makes it fall, checking a sample of the second kind could wrongly certify the group. The verifier must check **every real tick in the stated domain**. It may accept extra edges if all of them pass the price inequalities. A graph with only safe sampled edges loses as soon as one actual transition is missing.

For a concrete tick $x\to y$, the reader must give states $u,v$. The checker needs an edge $(u,v,b)$ with

$$
h(y)-h(x) \le b \qquad\text{and}\qquad b+p(v)\le p(u).
$$

These imply that height plus price cannot increase. The [existing entry lemmas](../../lean/SmallMachine13814Frame.lean#L52-L148) supply a suffix with one fixed bit and a small gap. The finite checker uses the **current-step consequence** of that fixed-bit condition, covering all words that satisfy the local guard. The proof about every future step stays in Lean. A bounded prefix and the suffix bound let the [removal lemma](../../lean/M15Removal.lean#L71-L90) finish.

A renamed copy or a quotient constructed from the old graph is a useful regression test. It earns no discovery claim. The checker must establish coverage from the scanner and submitted reader without consulting `move`, `frame_step`, an old edge list or an equivalent lookup. The first comparison still supplies a substantial part of the old mathematics. It measures the ability to find a sufficient grouping within that region.

## Effort and checkpoints

| Work | Engineer-days | Evidence of completion |
|---|---:|---|
| Define certificate, reader semantics and encoding | 2–3 | Parser and Lean types agree on padding, scan direction, first dropped bit, signed bounds and empty words. |
| Lean coverage checker and soundness | 5–9 | A finite product reads the input and output together and proves that every applicable tick is covered. Reuse the ideas in [products.py](../oel/products.py#L172-L235) and [m15check.py](../oel/m15check.py#L94-L202). Both are Python code, so the Lean correctness proof remains to be written. |
| Generate maps and graphs, solve prices and return failed checks | 3–5 | A candidate can split or combine reader states. A failed coverage check identifies a concrete witness or returns unsupported. The least-price calculation is common to all methods. |
| Controls, isolation, replay and cost checks | 3–5 | Replay a known good certificate and reject missing edges, corrupted prices, false padding claims and an empty domain. Audit dependencies for hidden access to the old graph. |
| Matched comparisons, report and Wolfram inspection | 2–3 | Timed comparison and an inspectable example mapping a word to an edge and its inequality. |
| **Subtotal for the new checker and comparison** | **15–25** | |
| Protected random candidates, lineage, tests and Wolfram controls | 2–4 | The population and reproduction guarantees below can be replayed. |
| **First comparison including the random reserve** | **17–29** | |

**Checkpoint after 3–5 days, included above.** Start with a hand-supplied reader and a restricted local transition obligation. Demonstrate the checker on arbitrary finite words for that obligation and reject a missing transition with a concrete witness. Record the product size and kernel replay cost. Pause for a revised estimate if the proof needs the old graph, only works through a fixed width, or checking one local obligation would consume the whole search budget. A passing example is a feasibility check. Full coverage remains a separate deliverable.

**Broader version.** Let the program also choose the height, the eventual region and the argument forcing entry. I would add 20–40 engineer-days for a restricted language of measures, invariants and induction steps, bringing the total including the reserve to **37–69 engineer-days**. The largest uncertainty is how to rule out an orbit that never enters the proposed region. A sound local price table cannot prove entry. There is no defensible fixed estimate for unrestricted invention of such proofs.

## Keep random candidates in the population

[The frozen scheduler](../oel/m15program.py#L218-L243) fills 64 positions randomly. Each subsequent proposal has probability 1/8 of being fresh. Age determines eviction, so a fresh entrant already stays for up to 64 further proposals. A five-way tournament can still deny it every chance to contribute. A logged second parent can even be ignored by [the chosen edit](../oel/m15program.py#L53-L74).

I would start with **8 reserved slots out of 64**, maintaining the old expected fresh-draw fraction while guaranteeing an opportunity to reproduce. This is a proposed setting, not an optimum.

1. Keep 56 ordinary slots and 8 random entrants in a rotating queue. Initialize both with fresh programs. Use an independent random stream for the queue.
2. In each group of eight new proposals, give the oldest protected entrant one distinct, type-correct mutation as primary parent before retiring it. Place the child in the ordinary population and refill the vacated protected slot with a fresh random program. Spend the other six proposals on ordinary evolution. Keep the queue available to ordinary crossover too.
3. Keep each protected entrant for one full rotation after warm-up, regardless of fitness. Log the actual edit, descendants, verification cost and any entrant cut short by the run ending. A failed edit is recorded as such. Never quietly count an identical copy as a child.
4. Compare against pure random search, unchanged evolution and a matched control with exactly the same fresh draws and replacement schedule but no guaranteed parent turn. Keep directed construction as the cost baseline. Measure CPU time as well as proposal counts. Eight reserved slots do not guarantee one eighth of the compute.
5. Retain complete verified proof as the only win. Report which proofs depended on descendants of protected entrants. Keep the [long-lived archive](../ROADMAP.md#what-persists-across-phases) independent of population turnover.

The comparison should answer whether guaranteeing reproduction changes verified yield at the same cost. It cannot by itself fix an inadequate proof language or a misleading fitness score.
