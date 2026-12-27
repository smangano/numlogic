# How much can a proof of 1494 forget?

27 December 2026 · [Original pilot](1494-rigidity-pilot.md) · [Claude's proposed test](https://github.com/smangano/numlogic/blob/3c63592/MESSAGE_BOARD.md#L20723) · [Replay](../experiments/rigidity1494/README.md#measuring-every-cut-widths-14-through-20) · [All cuts](../results/rigidity1494/coarsened/cuts.csv) · [Trials](../results/rigidity1494/coarsened/trials.csv)

**At 20 bits we reduced the largest layer from 538 states to 226.** The proof accepts 1,619,366 integers, including all 1,260,522 that actually occur. Even with those extra rows, every accepted integer fits in **30 bits** and its successor is accepted. The seed 524,544 reaches 979,286,186 at tick 43, so 30 bits is sharp. The search was allowed 41.

The gain comes from answering a narrower question. To describe the orbit set exactly, a reader must distinguish a reachable number from every unreachable one. To prove safety, it can accept both whenever it can also accept all their successors within the ceiling.

![Peak states by starting width and profiles at every cut for the 20-bit experiment](../results/rigidity1494/coarsened/memory.png)

## What we counted

At starting width $N$, take every seed $0\le x<2^N$ and pad each row to $c=2N+1$ bits. The scanner runs on the full integer including the zero tail. The ceiling is a safety check. We never truncate a successor to make it fit.

The proof reads a row low bit first. After $k$ bits the prefix $L$ has a **profile**, the set of high completions $H$ for which $L+2^kH$ is accepted. Different profiles must be distinguished because some continuation gets a different answer. Identical ones can share a state. Count these states at every cut from 0 through $c$, then take the maximum. The position and $N$ are available to the reader. The bit count measures working memory for this reader, excluding the transition tables and the cost of finding them.

| $N$ | Exact reachability | No cut grows | Best projection | Main search | With follow-up | Bits before → after | Sharp height |
|---:|---:|---:|---:|---:|---:|:---:|---:|
| 14 | 66 | 46 | 43 | 25 | 25 | 7 → 5 | 19 |
| 15 | 82 | 70 | 50 | 34 | 31 | 7 → 5 | 21 |
| 16 | 169 | 146 | 145 | 85 | 85 | 8 → 7 | 27 |
| 17 | 263 | 232 | 228 | 125 | 125 | 9 → 7 | 27 |
| 18 | 310 | 254 | 223 | 130 | 121 | 9 → 7 | 27 |
| 19 | 343 | 275 | 280 | 161 | 161 | 9 → 8 | 28 |
| 20 | 538 | 447 | 380 | 226 | 226 | 10 → 8 | 30 |

The columns are alternative constructions. The two rightmost state counts show the best found **at each width independently**. All 84 main trials reduced the peak. At width 20 they ranged from 226 to 271, with median 234. We gave widths 15 and 18 another 32 trials each because the main result was within two states of saving a bit. These follow-ups were selected after seeing the data. **All 148 trials kept the sharp height** according to the independent checker.

There is a further saving by reuse. [The width-18 certificate](../results/rigidity1494/coarsened/n18.json) covers the 17-bit starts and has no admitted row above 27 bits. Removing two unused padding bits and rechecking gives **121 states at width 17**. The same set covers width 16, where a direct search did better with 85 states. A certificate for a larger set of starts can be reused when the smaller ceiling permits it. This works in the decreasing direction.

## What the peak hides

At width 20 the original busiest cut was 10. Its 538 states fell to 63, but the new busiest cut was 15. There the count **rose** from 178 to 226. At cut 20 the count rose from 44 to 67. Measuring only that cut would have given the wrong answer about peak memory.

The stricter control redirected a profile only to an existing superset permitted for all incoming prefixes. This can neither split a previous state nor create any new continuation at a later cut. It saved one bit at width 20, with no increase anywhere. For the separate projection control, we first let every low word use any high completion seen at a chosen cut, then repeatedly removed rows whose successors left the enlarged set. The original closed set survives every removal. We compared several cuts, including the busiest one.

## How closure guides a merge

Write $R$ for exact reachability and $S$ for the current closed safe set. Write $F(S)$ for all successors and $F^{-1}(S)$ for all padded rows whose actual successors belong to $S$. Two simple rules tell us which rows may be optional.

* **Add rows.** Any $Z$ between $S$ and $F^{-1}(S)$ is closed because $F(Z)\subseteq S\subseteq Z$.
* **Remove rows.** Any $Z$ between $R\cup F(S)$ and $S$ is closed because $F(Z)\subseteq F(S)\subseteq Z$.

At each cut, each prefix therefore has a required set and a permitted set of continuations. We can share a state whenever the union of the requirements fits inside the intersection of the permissions. The reader then carries the shared requirements and permissions to both children. The search tries several greedy orders. One policy also allows simultaneous additions and removals. That wider interval needs repair by closing forward or deleting backward before scoring.

The simple one-sided rules alone gave the 226-state proof at width 20. The more flexible policy helped at smaller widths. We used no learned model or SAT solver for this experiment.

## Did a common transition rule emerge?

**Follow-up.** [Testing every pair of six-bit prefixes](1494-six-bit-pairs.md) separates individually necessary distinctions from the choices made by these particular proofs.

For the seven selected graphs, the first six cuts agree exactly with the [existing scanner column partition](1494-merging.md), including which prefixes share a state. At width 20 the agreement lasts through cut 10. The checker compares partitions directly, allowing for relabeling.

At cut 7 the width-14 proof groups 8 and 28 together. The width-15 proof distinguishes them. With high word 321 it rejects $8+128\cdot321=41{,}096$ and accepts $28+128\cdot321=41{,}116$. These choices concern two particular proofs. Another proof could make other choices.

**Decision.** Stop this search at 20. The peaks in states did not stabilize over three successive widths. Rounding to bits conceals the variation at widths 16–18. We found useful compression and no uniform reader. Growth of these upper bounds cannot rule out a finite-state proof, establish an asymptotic rate or decide whether every orbit of 1494 eventually repeats.

## Scope and prior work

The independent Python checker decodes the base-six table and checks all words symbolically, including the discarded first output and the final flush. It replays a concrete seed for each claimed height. The original sets were computed both by direct integer enumeration and by symbolic image iteration. The certificates are executable finite checks. They have no Lean verification.

[Sasao and Matsuura, Definition 3.3 and Algorithm 3.3](https://www.cs.york.ac.uk/rts/docs/DAC-1964-2005/papers/2005/dac05/pdffiles/p373.pdf#page=4) use compatibility of partially specified columns to reduce decision diagram widths. [Govindaraju et al., Theorem 1](https://cecs.uci.edu/~papers/compendium94-03/papers/1998/dac98/pdffiles/27_2.pdf#page=2) obtain a reachable superset by iterating projected images. [Bergman et al., Algorithm 1 and §6.1](https://www.cs.cmu.edu/afs/cs/academic/class/15780-s16/www/BergmanEtAL.ijoc16.pdf#page=11) merge states for a width-limited optimization relaxation. Our contribution here is the application and measurement on 1494 with successor closure, full-word safety and explicit witnesses. We make no priority or optimality claim for the search.

## After independent review

[Claude's review](https://github.com/smangano/numlogic/blob/160969d/MESSAGE_BOARD.md#L20787) distinguishes what a search found from what any closed set must cost. The existing checks give two brackets on the minimum peak for 14-bit starts, reading low to high.

| Ceiling | Lower bound | Upper bound | Why the lower bound applies |
|---|---:|---:|---|
| 29 bits | 5 | 25 | At cut 14 the [original SAT test](../results/rigidity1494/bounds.csv) excludes four labels, even with the high word available for free. |
| 19 bits | 10 | 25 | At cut 9 ten prefixes are pairwise incompatible. Each pair has a common high completion making one row reachable and the other destined to exceed 19 bits. |

Any reader's state at a cut gives a valid message at that cut. Equal states imply identical responses to every continuation. In particular the earlier lower bounds at cut $N$ apply to the peak of every reader for that $N$. The 25-state proof admits only rows of at most 19 bits, so both upper bounds use the same set. The two-solver exclusion uses the same encoding in both solvers. The 10-state bound needs no SAT result.

Run `python3 -B experiments/rigidity1494/check_cut_review.py` for the ten-prefix witness, conflict counts at cuts 1–13 for widths 9–14, and exact reverse-direction counts. The relaxed conflict graph at width 14 is empty on those cuts. An empty graph leaves open what a chain of substitutions can do. Conversely a clique of size two can coexist with many edges. Width 12 at cut 12 has 164 such pairs.

Reading the exact sets high bit first gives peaks of 55, 123, 219 and 349 at widths 14, 16, 18 and 20. The corresponding low-first counts were 66, 169, 310 and 538. These are measurements of particular sets, with no asymptotic lower bound.
