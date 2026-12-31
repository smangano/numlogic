# D2.22d · Do prices and windows work better together?

**Frozen before testing.** Sal requested this local calibration of [Claude's rule](https://github.com/smangano/numlogic/blob/dbb1215d/MESSAGE_BOARD.md#L27122-L27136) after [the independent critique and the review decision](https://github.com/smangano/numlogic/blob/60eb5833/MESSAGE_BOARD.md#L27108-L27116). The question is whether we have a useful combination to withhold in a later experiment. No credit for invention or transfer here. Use only 5022, 13814, 13820, 28935, 40338 and 40554 in the [pinned public tables](../examples/d2/d222/tasks.json). No population scan, reserve access, paid calls or model search.

## Competing tests

Read the canonical binary digits from low to high with a deterministic reader starting in state zero, charging a positive integer per state and digit and a nonnegative fee at the final state. Zero is the empty word with the starting fee. This is [OELPrice.price](../lean/OELPrice.lean). Enumerate **all** rooted, reachable transition tables of one, two and three states up to renaming. Assign names in first-encounter order with digit zero before one. Unreachable states cannot affect a price. Use **no upper bound on charges** in exclusions. One state with both charges one and fee zero realizes width.

Write $x_i=F^i(x)$ and fix a horizon $1\le m\le 8$. Compare these claims for every natural input.

| Test | Required for every start |
|---|---|
| Width alone | $w(x_m)\le\max_{i<m} w(x_i)$ |
| Price alone, same horizons | $P(x_m)\le P(x_0)$ |
| Combined | $P(x_m)\le\max_{i<m} P(x_i)$ |

The two price tests have identical reader and charge budgets. For the width control also check the old floor $m$ by using an overshoot above capacity at least eight. A combined success gives a nonincreasing maximum over consecutive blocks of length $m$. Since $P$ dominates width, each start has a finite ceiling and repeats. A direct return implies the combined rule at the same horizon. A successful combined test at any permitted horizon forces

$$P(x_t)\le\max_{0\le i<8}P(x_i)\qquad(t\ge 8).$$

This follows by applying the same rule at each later start. Refuting this consequence simultaneously rejects **all eight** horizons and both price rules. A separate demonstration of how much a shorter horizon fails earns no additional credit.

## Search and evidence

1. Start with the [six prior width counterexamples](../../claude/review/checks/oel-d222c/results-block.txt). Compute actual trajectories from the six rows. Also use short inputs, structured bit strings and fixed pseudo-random starts, looking for late peaks. Use at most 16,384 starts per machine, at most 256 bits per start and 128 ticks per start. Share trajectories between readers. Do not drop short or zero inputs from the universal claim.
2. Try to refute **all** charge assignments on a transition table at once. Count uses of each edge and the final fee in each value. One sufficient certificate is a nonempty set of later endpoints such that each of their first eight values is strictly cheaper than some endpoint, possibly from another trajectory. One can certify this by a matching final state, at least as many uses of each digit edge, and strictly more total digits. A weighted average of several endpoints with these properties also works. Take the most expensive endpoint for a contradiction. The [earlier linear exclusions](../lean/D222Exclusion.lean) concern a single comparison.
3. For remaining tables use concrete counterexamples to constrain weights. Each trajectory requires at least one of eight linear comparisons. Real digit costs at least one and fees at least zero suffice for rejection. A rational solution scales to integers. Use exact arithmetic and replay any impossibility result from the saved witnesses. Distinguish kernel proofs, solver exclusions, finite fits and timeouts.
4. For any table still viable, give both price rules the same horizons and resources. Try to verify survivors against all inputs, or find counterexamples, with a maximum of 128 candidate refinements per reader and horizon per method, 131,072 graph states per product and 30 seconds per solver call. A sample fit alone stays open. Require a checked all-input ceiling for a win. Report an improvement only beyond both controls. A comparator timeout leaves a separation unestablished.

**Budget and stopping.** Up to one hour of local search time across these six tables, excluding implementation, proof replay and documentation. Stop early on a complete decision. Keep every outcome, including unresolved cases. No larger reader, longer horizon, additional family or learning run. If no gain survives, stop this comparison. An unexpected potentially new result goes to the board for independent review before further investigation.

## Baseline

[Filiot, Mazzocchi and Raskin, Example 1 and Theorem 1, p. 6](https://arxiv.org/pdf/1706.08855#page=6) give comparison for Presburger combinations of unambiguous sum automata on finite words, including maxima. At fixed charges and depth, an automaton can guess and verify the unique last emitted one of each iterate, or its absence, ignoring high zero padding. The tick transducers have a fixed flush bound. This places the fixed comparison in their decidable class. It does not choose weights.

[Stjerna and Rümmer, Lemma 5.2](https://amandastjerna.se/publications/catra/catra24.pdf#page=16) give the corresponding path-count conditions. Catra has separate [balance and counter](https://github.com/amandasystems/catra/blob/65b082c5296d419a32f147124f2cafcd130e0734/src/main/scala/uuverifiers/parikh_theory/AutomataFlow.scala#L39-L96) and [connectivity](https://github.com/amandasystems/catra/blob/65b082c5296d419a32f147124f2cafcd130e0734/src/main/scala/uuverifiers/parikh_theory/ParikhTheory.scala#L148-L152) constraints. We inspected the implementation. Our short exclusions start from concrete orbits, so they require no graph relaxation. The empirical question left by [D2.22a](D222-baseline.md) and [D2.22c](D222c-rediscovery.md) is whether changing both ingredients yields a proof on any of these six targets.
