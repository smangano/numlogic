# What a slow orbit forces a ranking to remember

**Decision, 24 December 2026. Stop this ranking format on both scanners.** The [slowest 17-bit seeds](entry-pair.md) supply exact constraints on a proposed proof. Even after [clipping signed scores at zero](#does-clipping-the-score-at-zero-help), the scanner state plus six recent cells on 13815 or five on 40374 cannot compute a valid rank. Both deadlines remain open.

## Recovering exact labels

Let μ(x) be the first tick on any cycle, or infinity if the orbit never repeats. Let n(x) be the bit length, with n(0) = 0. The deadlines are μ(x) ≤ n(x) + c, with c = 3 for 13815 and c = 4 for 40374. We seek an integer rank satisfying

$$
0 \le R(x) \le n(x), \qquad R(Fx) \le \max(0,R(x)-1), \qquad R(x)=0 \implies \mu(x)\le c.
$$

Every accepted rank would give the deadline. The rank reaches zero within R(x) ticks and stays there. In particular every periodic point has rank zero. For y at tick k of a seed x,

$$
\max(0,\mu(y)-c)\ \le\ R(y)\ \le\ \max(0,n(x)-k).
$$

If μ(x) = n(x)+c, both bounds agree throughout the orbit. This gives exact labels even when y has grown much wider than the seed.

There is a limit to this observation. If we already knew the deadline, the lower bound itself would be a valid rank. Computing it by running to the first repeat would assume the fact we seek to prove. The question is whether we can compute a suitable rank directly from the input word.

## Trying a weighted scan

Read the canonical word from low bit to high bit. Give every transition an integer charge, then add a final charge depending on the ending state. The rank is this sum. The reader may use the scanner state and the last m scanned cells, including their bits and incoming scanner states. The final state here is taken at the end of the canonical word, before the scanner’s zero extension. Any fixed final processing determined by this state can be folded into its charge.

Suppose extending word u by z brings the reader back to the same state and R(u) is positive while R(uz) is zero. Adding z a second time must incur the same change, since the transitions repeat and the final charge is the same. Consequently

$$
R(uzz)=2R(uz)-R(u)=-R(u)<0.
$$

All three words below are canonical. Appending bits is a comparison between different inputs, separate from taking a tick.

| Scanner | Seed | First entry | u | Forced rank of u | Appended z | uz, on a cycle | uzz | m |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| 13815 | 65552 | 20 | 4150613 | 1 | `1` | 8344917 | 16733525 | 6 |
| 40374 | 81924 | 21 | 498 | ≥5 | `11` | 2034 | 8178 | 5 |

- **13815.** Tick 16 reaches 4150613, so its rank is exactly one. Its six highest bits are all ones, processed on the scanner’s state-1 self-loop. The seventh one keeps the same state and history but brings the word onto a 15-cycle.
- **40374.** Tick 15 reaches 175, forcing rank two. The branch 498 → 943 → 1010 → 175 therefore forces rank at least five at 498. Its low-first word is `010011111`. Appending `11` gives `01001111111`, or 2034, on a 10-cycle. Those two extra ones traverse a state-1 to state-0 to state-1 loop. The last five scanned cells agree, including the incoming states.

Thus no choice of charges works for the stated memories or any shorter ones. Regardless of memory, nonnegative transition charges **without** a final charge also fail because appending a block can never reduce their sum.

## A separate bound on nonnegative readers

With nonnegative transition and final charges, a zero result forces every charge along the word to be zero. In each [terminal group at width 16](../results/countdown-width.json), every prefix has at least one witnessed continuation to a forced zero. Drop the common initial marker. All those prefixes have accumulated the same cost, zero. Each pair has a common ending forcing zero on one side and positive rank on the other, as checked in the [width study](countdown-width.md). Two such prefixes cannot reach the same reader state. Arbitrary deterministic readers with these nonnegative charges need **at least 21 states for 13815 and 22 for 40374**. These are lower bounds, independent of the previous window argument.

## Does clipping the score at zero help?

Let S be the raw signed sum, including the final charge. Try R(x) = max(0,S(x)). A forced positive rank fixes S exactly. A forced zero only gives S ≤ 0. This distinction lets the reader absorb the second copy of either block above.

The [trial](../experiments/ClippedRankTrial.py) gave Z3 an unrestricted integer variable for each observed transition and ending. For each sampled word x it imposed the orbit bounds above and required either S(Fx) ≤ 0 or S(Fx)+1 ≤ S(x). This disjunction exactly expresses the clipped step rule. We evaluated every successful model directly on all sampled ticks.

| Scanner | Cumulative sample | Distinct words | Free charges | Fit |
|---|---|---:|---:|---|
| 13815 | Original example including uzz | 51 | 168 | Yes |
| 13815 | Add all 47 deadline attainers of width 17 | 145 | 378 | Yes |
| 13815 | Add the orbit from 67065173 | 149 | 378 | Impossible |
| 40374 | Original example including u, uz and uzz | 44 | 124 | Yes |
| 40374 | Add all 29 deadline attainers of width 17 | 133 | 203 | Impossible |

Each sample includes the entire orbit through its first repeat. The original examples include the least 17-bit attainer for each machine. A successful fit only certifies the sampled constraints. The following contradictions independently rule out every choice of integer charges.

### 13815 · one more extension test

Start with u = 4150613. The score must equal 1. Appending one high bit 1 reaches the periodic value 8344917, so the score falls by at least one. The reader returns to precisely the same context. Every further 1 therefore changes S by the same amount.

| Ones appended to u | Value | First cycle entry | Consequence |
|---:|---:|---:|---|
| 0 | 4150613 | 4 | Rank exactly 1 |
| 1 | 8344917 | 0 | Rank exactly 0 |
| 4 | 67065173 | 4 | Rank at least 1 |

Four copies force S ≤ −3, hence R = 0. But 67065173 needs four ticks to enter its cycle, one more than allowed at rank zero. **This also rules out any clipped additive reader that reaches the same state after u and u1.** It need not use the scanner state or a particular window.

### 40374 · two slow orbits suffice

Seeds 82560 and 83200 both enter at tick 21. Their first 17 steps force the following labels. A repeated value has the same rank on both orbits.

| Value | Seed | Tick | Forced rank |
|---:|---:|---:|---:|
| 82560 | 82560 | 0 | 17 |
| 123840 | 82560 | 1 | 16 |
| 20640 | 82560 | 2 | 15 |
| 1935 | 82560 | 7 | 10 |
| 124800 | 83200 | 1 | 16 |
| 1950 | 83200 | 7 | 10 |
| 94 | Both | 10 | 7 |
| 47 | Both | 17 | 0 |

Consider two lists, counting repeated words separately.

```text
Left     82560  123840  123840  1950  1950  47  47
Right    20640  124800  124800  1935  1935  94  94
```

Count each transition by the current scanner state, up to five preceding (state, bit) pairs, and the next bit. Count each ending in the same way with a distinct end symbol. The two lists have **exactly the same counts for all 39 kinds of charge that occur**. The reader must assign both lists the same total raw score.

On the left, S(47) ≤ 0, so the total is at most 17 + 2·16 + 2·10 = **69**. Every rank on the right is positive, so the total is exactly 15 + 2·16 + 2·10 + 2·7 = **81**. This is impossible. Remembering fewer cells just groups some equal counts together.

### Would real weights help?

No, provided we keep the same unit descent rule. Rounding a nonnegative real rank up produces an integer rank satisfying all three conditions, since rounding up commutes with subtracting one and clipping at zero. Hence a forced positive label k implies k−1 < S ≤ k for the real score. A forced zero still implies S ≤ 0.

For 13815 the first copy still takes a strictly positive score to a nonpositive one. Repeating the same change keeps it nonpositive. For 40374 the left total is still at most 69. The right total exceeds 81−7 = 74 because each of its seven terms loses less than one. Both contradictions survive.

## Scope and replay

The [stopping rule](https://github.com/smangano/numlogic/commit/6c40a91) was a checked inconsistent subset for the same memories or a candidate suitable for all-width testing. Both machines reached the first condition. Changing the optimizer, training longer or adding more seeds cannot fix either contradiction. The examples do not rule out different memory, more history, nonlinear combinations of multiple scores or other proofs of the deadlines.

Run from the repository root.

```sh
python3 -B -O experiments/CheckTightRanks.py
python3.14 -B -O experiments/ClippedRankTrial.py
```

The [replay](../experiments/CheckTightRanks.py) uses only standard Python. It checks the first repeats, scanner contexts, identical charge counts and the earlier terminal groups including their zero completions. It compares ticks with the independent [arithmetic recurrences](../results/small-machine-arithmetic.json). The impossibility arguments above require no solver. The second command reproduces the finite fits with Z3 4.15.4 and a ten-second allowance per solve. An unknown answer aborts the run. See the [source comparison](../PRIOR_ART.md#entry-and-repeated-scanner-columns-on-13815-and-40374).
