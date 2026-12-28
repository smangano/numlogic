# Can evolution find useful ways to group the inputs of 1494?

**Revised after [independent review](https://github.com/smangano/numlogic/blob/6072f47/MESSAGE_BOARD.md#L24098), 28 December 2026.** [Coverage checkpoint](../../milestones/M15-coverage.md) · [Prior art and gap](../../../PRIOR_ART.md#evolving-groupings-on-1494) · [Review request](https://github.com/smangano/numlogic/commit/1b47ef4) · [Roadmap](../../ROADMAP.md)

**[Validation passed on unrelated controls](VALIDATION.md).** The 1494 pilot has not run. Sal authorized the validation stage only. The 91 exclusions remain sealed, including the proposed one-bit reach check. No SAT calibration is part of this revision. Freeze the design and decide separately whether to run the pilot. Opening the benchmark is a further decision.

## The question

Can selection, inheritance and combination produce a small reader that proves a stronger restriction on growth than the best comparable direct construction? A second question is whether two partial discoveries together prove something that neither proves alone.

[Representation](#1-what-is-supplied-and-what-can-evolve) · [Scoring](#2-how-a-grouping-earns-credit) · [Controls and limits](#3-variation-preservation-and-controls) · [Evidence](#4-what-counts-as-discovery-before-looking-at-the-benchmark) · [Blind audit](#5-the-independent-audit)

Consider grouping integers by whether they grow or shrink on the next tick. Two successive gains put a loop on the growth group. A graph with that loop allows gains forever. Each edge has a real witness, yet the next edge may need a different integer. A useful grouping distinguishes the two situations. Evolution gets to decide **which distinction is worth remembering**.

The intended outputs are readable groupings, certified growth bounds and forbidden sequences. Keep all three even if a faster method wins the same benchmark. A rate bound alone does not settle whether every orbit cycles.

## 1. What is supplied and what can evolve

Let $F$ be the actual [1494 tick](../../../lean/SmallMachineSlow.lean). Let $w$ be ordinary binary width, with $w(0)=0$. Every nonnegative integer is an allowed start, at every tick. No candidate may select a guard, charge, terminal fee, edge or starting distribution.

Supply the one-step observation $m(x)=w(F(x))-w(x)$. The symbols G, S and Z denote $+1,-2,0$. Check the [scanner rule](../../../notes/1494-speed.md#1-the-two-models) and the zero case independently for all inputs. A positive word ends in a 1. The incoming state at that bit determines which move occurs. This elementary observation is given to **every** method.

A genome is a total finite reader with a root, a successor for each bit and an output label on each state. It reads a canonical binary word from low to high. The empty word represents zero. Write $R(x)$ for its label. The graph vertex of $x$ is

$$
v(x)=(m(x),R(x)).
$$

Thus even a constant reader sees the one-step move. The search earns credit only for what it adds. This also blocks the [zero-cost submission](../../../claude/review/checks/oel-coverage/Vacuous.lean).

**A concrete edit.** Suppose two integers both grow. For one, the next value grows again. For the other it shrinks. A child can remember that difference by splitting the growth group according to the successor's group. The reader can compute this on the *current* word by simulating the output scanner while it reads. The intriguing case is a small child that remembers this extra detail only where it matters. The uniform control below remembers it everywhere.

**Charge for memory.** Build the joint reader for $v$, mark noncanonical nonempty words ending in a high zero with a distinct invalid output, trim unreachable states and minimize as a Moore machine. Invalid words still have continuations. Rename group labels by their first canonical witness in length then low-first lexicographic order, separately within each move. Number minimized states by breadth-first traversal, zero first. Compare these normalized partitions, rejecting pure renamings. Count all joint reader states, including the fixed observation and intermediate states. Also report graph vertices, edges, product rows, intermediate construction peak and replay cost. A small number of final labels can hide large memory.

**Report three numbers per reader.** Let $B$ be the minimized state count with the supplied observation and a constant grouping, and $N$ the minimized joint count. Report $N$, $B$ and the increment $N-B$. Apply limits to **total** $N$ for every method. The increment measures extra states after minimization. It need not equal the size of an independent reader for the proposed distinction. Recheck the fixed cost during the eventual freeze. [Claude’s existing check](../../../claude/review/checks/oel-groupings/observation_cost.py) gives $B=5$ on 1494.

| Total state cap | Fixed observation | Maximum additional states |
|---:|---:|---:|
| 16 | 5 | 11 |
| 32 | 5 | 27 |
| 64 | 5 | 59 |

## 2. How a grouping earns credit

Build the least one-tick graph. Include $i\to j$ exactly when some canonical $x$ has $v(x)=i$ and $v(F(x))=j$. Keep one integer witness per edge. Compute reachability with the synchronous scanner and the two copies of the reader, including the dropped bit, high padding and final flush. Relabel every edge by the **actual move of its source**. Do not infer a move from a one-sided bound. A bound of $+1$ permits a shrink too.

There are two directions to check. The [generic theorem](../../../lean/OELCoverage.lean) can exclude omitted edges on all words. The independent observation proof ties source labels to exact moves. Replaying each retained witness rules out extra edges. An overapproximation would still give a safe upper bound, but could unfairly penalize its producer. Exact graph construction is shared by all methods.

For every candidate compute the following, without an orbit sample.

1. **Growth ceiling.** Minimize the maximum mean gain $\rho=a/b$ around a graph cycle, using exact fractions with $b>0$. Include zero and all possible starting vertices. Obtain an integer potential $p$ satisfying $b\,m(i)-a\le p(i)-p(j)$ for every edge. Here $m(i)$ denotes the move component of vertex $i$. A cycle attaining the mean certifies optimality **on this graph**. It need never be realized by an orbit.
2. **Transient allowance.** At that rate take $p(i)$ to be the maximum adjusted weight of a path starting at $i$, including the empty path. Nonpositive cycle weights let us stop at simple paths. Minimize $K=(\max p-\min p)/b$. Summing the inequalities yields $w(F^t(x))\le w(x)+\rho t+K$ for every $x,t$. The all-width intercept can differ from that of a result restricted to large inputs.
3. **Short consequences.** From all start vertices, propagate sets of possible destinations for every G/S word of lengths 1 through 8. Count distinct words the graph still allows, not the number of paths. Call the sum $A$. This fixed diagnostic examines the entire binary alphabet at those lengths. It never queries which words are in the benchmark. Distinct missing words give a diversity signal even when rates tie.

Rank lexicographically by smaller $(\rho,K,A,\text{reader states},\text{product rows})$ with normalized bytes as final tie-break. For each memory limit keep the best eligible reader ever seen. A smaller $A$ can guide search but cannot by itself win a discovery claim. Counting how many inputs shrink immediately would reward information all readers already receive.

**Proof boundary.** During search use exact finite algorithms and retain replayable rows, edges, witnesses, potentials and extremal cycles. Before reporting a certified result require independent regeneration and kernel checks of coverage, the fixed interpretation, path composition and the potential. The [indexed checker](../../../lean/OELCoverageIndex.lean), [move proof](../../../lean/OELGroupingMoves.lean) and [composition lemmas](../../../lean/OELGrouping.lean) now implement these checks for the validation controls. Independently verify the scanner hypotheses and instantiate the checks with each submitted finalist before drawing conclusions about a new machine. A missing proof, timeout or unsupported product is inconclusive. Never silently substitute a runner-up after a failed check.

## 3. Variation, preservation and controls

A fresh reader uses 1, 2, 4, 8 or 16 raw states with equal probability. Choose successors uniformly, start at zero and choose each output independently from two labels. The raw table is only a construction device. Use the normalized joint reader for subsequent edits. Treat its old vertex IDs as editable labels, including a spare label for the former invalid output if redirected. Never edit the independently computed observation. Reattach the true move, normalize and charge for the resulting partition after every edit.

Choose uniformly among the following five edits. Select eligible operands uniformly within the edit. An impossible edit, duplicate or overflow consumes an attempt and is logged.

- Redirect a bit transition.
- Clone a state, divert one incoming arc and change one outgoing arc of the clone.
- Split a group by giving one state a fresh label, or merge two output groups within one move, with equal probability.
- Split a class $C$ according to whether $F(x)$ belongs to a chosen successor class $D$. Construct $C\cap F^{-1}(D)$ by a regular preimage. This gives the search the same refinement operation as a direct control.
- Take the joint partition of two parents, then minimize. Retain provenance for both. This can expose a restriction that is invisible to either parent.

**Evolution.** Begin with the constant reader and 15 fresh draws. Every eighth subsequent attempt is fresh. Otherwise draw parents independently from the archive.

Use one cell per pair consisting of the exact set of missing G/S words of lengths 1–5 and the smallest fitting memory band. Keep the best reader per cell. Sample cells uniformly. This is a small [MAP-Elites style archive](../../../PRIOR_ART.md#evolving-groupings-on-1494).

Keep an append-only record of every distinct partition and its parents outside the breeding population. For each parent and child with different partitions, record a pair of input words grouped together by one and separated by the other. This can be extracted from the reachable pairs of labels in the two-reader product. A rare law can survive even if its immediate effect on the rate is zero.

| Control | What it tests |
|---|---|
| Move alone | The shared initial candidate of every run. No separate budget. |
| Uniform future | Start with $P_1=m$ and construct $P_{h+1}(x)=(m(x),P_h(F(x)))$. Minimize, build the same exact graph and retain each affordable depth. This is the obvious mechanical solution when memory is unrestricted. |
| Directed refinement | Use deterministic beam search from the move partition. Keep several competing refinements within the same total budget. See the rule below. |
| Fresh random | Same initial draws, then independent fresh tables. Tests the value of construction from parents. |
| Neutral inheritance | Same edits, initialization and fresh schedule as evolution. Choose parents uniformly from all distinct admitted readers seen so far, regardless of score or cell. Tests the combined value of selection and archiving. |

**Directed beam.** Use [one budget for the whole beam](../../oel/grouping_policy.py), including the initial candidate. Keep up to three distinct children per disjoint total-state interval (1–16, 17–32, 33–64). The intervals allocate beam slots only. At reporting time each band includes **all** candidates at or below its cap.

1. Give each parent an ordered queue of edge splits. Start with the shortest maximum-mean cycle, breaking ties by the least rotation in canonical vertex order. Then consider all remaining edges in lexicographic order. A split asks which members of the source class go to that destination.
2. Visit parents round-robin, one attempt per turn. Count duplicates, empty splits, rejected candidates and overflows. Admit only strict refinements. Deduplicate by the normalized joint reader over the full run.
3. After each round retain the three best children in each occupied interval using the public ranking. Order the new frontier by increasing interval and rank. Preserve every distinct affordable candidate in the comparison archive, even when pruned. Stop at an empty frontier or the shared limit. Count setup and final ranking in the run clock. Discard late work and flag a timed-out comparison as incomplete.

**Why these direct controls matter.** The next $h$ moves form a regular grouping by repeated preimage. A path in its graph must agree with the starting class on the first $h$ moves. With enough memory this mechanically recovers any fixed list of impossible words under the same start conditions. The value of an evolved grouping lies in what it remembers selectively under a constraint. See [the quantitative abstraction baseline](../../../PRIOR_ART.md#evolving-groupings-on-1494).

Direct methods get the same state and work ceilings. Charge for unsuccessful constructions. Do not equate a weakness in fresh random tables with an advantage over directed refinement. The neutral comparison cannot separate selection from diversity preservation.

### Proposed limits and stop

| Budget | Proposed limit |
|---|---|
| Normalized states | Report at 16, 32 and 64 states within one run capped at 64 |
| Per proposal | 4,096 reachable cut keys and 16,384 intermediate automaton states |
| Per run | 512 attempted proposals or 120 worker CPU seconds, whichever comes first |
| Whole pilot | 24 stochastic runs plus two direct runs, at most 3,120 worker CPU seconds |
| Independent verification | 1,800 CPU seconds total, deduplicating identical certificates |

- Before running on 1494, validate the producer on unrelated small scanners and synthetic graphs with known answers. Include a false move label, a missing edge, an extra edge, a positive-weight cycle disguised by a false potential, an impossible path whose individual edges are real, and a state renaming. Require independent replay and an indexed or otherwise affordable certificate check. [Control results](VALIDATION.md) meet this precondition on small products. Stop on a disagreement.
- Compare like bands and show row counts. The smaller bands measure the best small result found within the larger run. A large parent can produce a smaller child. Disclose that lineage.
- Use paired seeds 0–7 for the three stochastic methods. Use separate streams for fresh draws, parent selection and edits. Couple the initial draws across all three and the subsequent scheduled fresh draws across both inheritance arms. Run each deterministic method once. Include generation, normalization, graph construction and scoring. Record actual CPU and elapsed time, including incomplete replays. Freeze seed derivation, tool versions, resource accounting, enumeration orders and code hashes before starting.
- No changes of grammar, reward, budget or seeds after looking at 1494 results. Stop on leakage or a failed soundness check. A retry after unblinding is a development run.

**[Eligibility for a separate reveal review](../../oel/grouping_policy.py).** Require complete verified results in every arm. An evolved finalist must meet at least one condition in the same band.

- Its certified rate $\rho$ is strictly smaller than **both** the uniform-future rate and the directed beam rate.
- It certifies an exclusion that passes the independent comparison and the entire control archive cross-check in §4.

A smaller transient allowance $K$ remains a useful finite-time bound and a ranking signal. It **cannot** break a rate tie for release. Neither a smaller $A$ nor a faster run can trigger review. An incomplete, failed or timed-out comparison blocks release. Keep the list sealed unless a subsequent explicit decision permits a single audit.

## 4. What counts as discovery before looking at the benchmark?

Lock one champion per run and band by the public ranking. Report all paired outcomes, including ties and failures. Across the eight seeds report how often evolution strictly improves the best direct rate, and the outcomes against its paired neutral and random runs. Eight runs on one machine give no population-level conclusion.

For each locked evolved champion compare its allowed move language with the controls in the same band. Look for the shortest word admitted by **every** control champion and excluded by this reader. Start every graph in the set of all vertices. Advance each set by the next symbol, using breadth-first search on tuples of sets, G before S. Stop at 100,000 tuples per comparison and report unresolved on hitting the cap. Exhausting the entire reachable product without a witness establishes absence for that comparison. Include this work in the verification allowance. Check the word independently by finite set propagation.

Cross-check that same word against **every eligible control reader archived in that band**, including those that lost on the main score. If any already excludes it, mark it shared and do not unlock on that witness. Do not shop for a substitute. For a positive comparison require concrete edge witnesses for each step used by the controls and a checked exclusion by the evolved reader. Also report the reverse comparison against the strongest direct reader so a tradeoff is visible. An abstract path in a control is a failure to exclude, never evidence of a concrete orbit.

Preserve parents when a product yields a stronger law. Check whether each parent separately still allows the excluded word or has a weaker rate. That shows complementarity in these graphs. Establishing that inheritance caused success requires comparison with the neutral and fresh runs. A useful partial result can be archived even if evolution loses overall.

**Keep the claims separate.** A cheaper proof of an old fact is compression. A stricter bound or an extra exclusion relative to our controls is a candidate contribution. On a promising finding pause, seal the partial results and request independent criticism and literature review immediately. Keep reviewers with access to benchmark-derived results outside the design and selection loop. Defer comparison with the old exclusions and their logical consequences until after lock and authorized reveal. If it stays sealed, leave the novelty question open. A result can matter even when its search was slower.

## 5. The independent audit

The list is public, and the designers already know the earlier result. The experiment can be blind **for the algorithms and selection process**. It cannot make the human designers ignorant of previous work. These are correlated, deliberately difficult examples from one machine. A count out of 91 is a descriptive recovery measure.

1. **Custody.** Pin repository revision `374c49e644314cd7ca38fc5459ad5814b36bd6a3`. The prior search log has Git blob `0be5a259d1ca5dbb1110a1bf561278fcc647b15f` and its independent checker has blob `215abc14cfb47eb82556d046c7be964eb53fc6e9`. A separate evaluator must verify the 91 records and their exact domains against [the earlier result](../../../notes/1494-speed.md#6-forbidden-patterns-the-ceiling-from-above), preserve order and multiplicities, and commit a digest of the sealed fixture before any pilot. Resolve discrepancies before launch. Do not copy the words into this protocol.
2. **Isolation.** Run all methods from an audited, clean export containing only the six scanner rows, common arithmetic and verification primitives, frozen search code and settings. No repository mount, history, network, prior logs, old proofs, readers, helper archive, benchmark code, human hints or per-word queries. In particular exclude the hand-written 1494 coverage example, including the example function in the existing Python producer. Audit imports and file access. Verify with a decoy fixture outside the allowlist and identical deterministic proposal prefixes in a second clean export. Do not use the old speed, list size, widths or word statistics as tuning targets.
3. **Lock.** Commit the full run manifests, rejected attempts, lineage, graphs and exact champion hashes for every method and band. Freeze the pre-audit conclusions. The evaluator gets those immutable outputs, never a live connection to search. No manual choice of which reader faces which word. No benchmark-based unions of successful readers.
4. **One reveal, after review.** For each locked graph test each forbidden move string from all start vertices. Count an exclusion only when the resulting set is empty. Separately test from the classes intersecting the benchmark’s permitted starting widths, using regular-language intersection on the frozen reader. Do not impose that same width floor at every later tick. Apply any further hypotheses literally or mark the record incomparable. Record all-width exclusions, additional domain-specific exclusions, surviving abstract paths and unresolved cases separately. Audit every method, including the deterministic controls. Require independent finite propagation checks and a verified starting-set inclusion before counting an exclusion. Never count a missing proof as an exclusion.
5. **Retire the list.** Publish the complete table once. Do not train, select a new champion or repeat an independent evaluation against the revealed answers. A different machine or a newly reserved task would be needed for another blind comparison.

**Wolfram view planned for implementation.** Inspect a selected reader, a concrete input and its successor, the groups they traverse, and the cycle or path responsible for the bound. Compare champions at equal memory, trace the parents of a useful split and display their separate evidence. Add the audit panel only to the offline report after the lock and reveal.
