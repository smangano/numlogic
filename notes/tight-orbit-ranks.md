# What a slow orbit forces a ranking to remember

**Two diagnostic examples, 24 December 2026.** The [slowest recorded 17-bit seeds](entry-pair.md) rule out a simple way of ranking both scanners. Even if the rank uses the scanner’s own state, remembers several recent cells and permits signed charges, it can be forced below zero. Both deadlines remain open.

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

## Scope and replay

Run `python3 -B -O experiments/CheckTightRanks.py` from the root. The [replay](../experiments/CheckTightRanks.py) checks first repeats, the two joins, the repeated scanner contexts, and the existing terminal groups including their zero completions. It compares every tick used in the orbit checks with the independent [arithmetic recurrences](../results/small-machine-arithmetic.json). The implications for all choices of charges are written arguments.

The argument allows larger or differently organized memory to separate u and uz. It also leaves open the case where a signed sum is clipped at zero before use as a rank. The two repeated blocks then need not force a negative rank. No search for such a reader has run.
