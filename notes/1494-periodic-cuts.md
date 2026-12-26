# Periodically changing boundary states on 1494

26 December 2026 · [Proposal](https://github.com/smangano/numlogic/commit/5d967f245dc43ab910eb155838cf752ff727c063) · [Search](../experiments/SmallMachine1494PeriodicCuts.py) · [Independent replay](../experiments/SmallMachine1494PeriodicReplay.cpp) · [All 840 cuts](../results/1494-periodic-cuts.csv)

**A periodic boundary can connect several genuine cycles. Every longer match found through height 20 preserved the period.** Five of the 28 period-24 cycles have at least one such match. All the matches lead to known cycles. The strongest example links five of them in succession.

The height limit matters. Even the shortest known doubling from 12 to 24 takes **38** low bits when the entire boundary schedule must match in the alignment below. This experiment cannot exclude another doubling at a greater height.

## The test

Read a binary integer from the low end, starting in state A. At each bit, table 1494 emits a bit and changes state. A tick discards the first emission. Here are the six entries as (next state, emission).

| State | Read 0 | Read 1 |
|---|---|---|
| A | A, 0 | B, 1 |
| B | C, 1 | A, 0 |
| C | A, 1 | A, 0 |

Suppose a known cycle has rows $x_t$ and least period $p$. Choose a position $d$ and remove its low $d$ bits in every row. Record three things at each phase.

* The high integer $H_t=\lfloor x_t/2^d\rfloor$.
* The state $s_t$ reached after reading the removed bits.
* The first bit $b_t$ emitted when scanning $H_t$ from $s_t$.

The high rows evolve correctly whenever the scan arrives in state $s_t$ at phase $t$. The low part receives $b_t$ in its highest position after the drop. Claude's [permanent cut](11286-boundary-cycles.md) is the special case $s_t=A$ throughout.

For each of the 14 period-12 and 28 period-24 cycles we tested all source cuts $0\le d<20$ and replacement heights $1\le h\le20$. A **longer match** must have $h>d$. The 20-bit budget counts the entire replacement block. We fix both the observed state and the emitted bit at every phase. Other possible state schedules for the same high rows are outside the test.

## What an edge means

At phase $t$, a vertex contains the $h$ bits immediately below the cut. Scan these bits $v$ from a state $q$. If the last state is $s_t$ and the emitted block is $u$, draw an edge to the next phase with block

$$
v' = \left\lfloor\frac{u+2^h b_t}{2}\right\rfloor.
$$

There are two questions.

1. **Can a strip survive?** Allow any incoming $q$ at every tick. Every longer actual extension restricts to such a closed walk. An empty graph after deleting sources and sinks excludes this height and all greater heights for that schedule. A surviving strip may need a different incoming state at each tick.
2. **Can an integer realize it?** Require $q=A$ on every edge. This gives a partial function. Its cycles give actual integers $2^h H_t + v_t$. We check every reconstructed tick on the uncut integers and measure the true least period. A cycle can take several laps of the input schedule. We impose no period cap.

In the first graph each edge also records $q$ and the low emitted bit. Append a new bit at the low end by choosing a transition ending in $q$. Its input extends the current block and the old low emission extends the next block. Removing the new bit projects each closed walk into a closed walk one level above it. This justifies pruning after each increase in height. A surviving edge need not itself belong to a cycle, since a path between two cycles can survive. The test uses only graph nonemptiness until the A requirement is imposed.

## Results

| Source period | Distinct sources | Cuts tested | Free strips alive at 20 | Sources alive at some cut | Sources with a longer integer match | Distinct ordered pairs |
|---|---:|---:|---:|---:|---:|---:|
| 12 | 14 | 280 | 174 | 14 | 5 | 8 |
| 24 | 28 | 560 | 344 | 28 | 5 | 10 |

The 8 and 10 pairs appear, respectively, in 78 and 54 matches when counting each cut separately. A pair can match at several cuts. The free test on its own passes every source if it can choose its cut. Even at $d=4$, the productive period-12 source P05 shares a pass with P01 and P08. At $d=0$ the first empty height is 4 for 36 sources, 6 for five and 7 for one. The exact test finds no longer match there, consistent with Claude's earlier result for a constant boundary in A.

### A chain of five existing cycles

The C numbers are one-based positions in [the verified seed list](../experiments/SmallMachine1494Holdout.py). Widths refer to the minimum integer of each cycle.

| Source → target | Widths | Bits removed from source | Bits used in target |
|---|---|---:|---:|
| C14 → C15 | 230 → 236 | 6 | 12 |
| C15 → C18 | 236 → 243 | 8 | 15 |
| C18 → C19 | 243 → 244 | 9 | 10 |
| C19 → C20 | 244 → 248 | 16 | 20 |

For example, removing 6 low bits from C14 and 12 from C15 leaves identical high rows and identical scanner states at the cut in all 24 phases. Each link can change the cut. The chain does not iterate one fixed substitution. All five cycles still have least period 24.

### Where the known doubling first shows up

[The earlier census](1494-structure.md#4-cycles-a-faster-census) found that all 28 period-24 cycles share a high part with P05, the period-12 cycle of `0x2c51ad79ef1bf331b4d6ca2f8b`. Align both cycles at their minimum, numbered phase 0. For a child wider by $w$ bits, compare the parent after removing $d$ bits with the child after removing $d+w$. Take the smallest $d$ for which all 24 high rows agree.

| Children | First shared rows, parent cut | Single differing phase, zero-based | First shared rows **and** states, parent cut | Repeated 12-tick state sequence there |
|---|---:|---:|---:|---|
| C02–C28 | 8 | 3 | 9 | `ABAABCBAAAAB` |
| C01 | 19 | 13 | 20 | `AAABBAAAAABA` |

At the first shared rows exactly one tick differs. The parent enters in A and the child in C, both reading zero. Both move to A but emit different bits. That bit becomes the top bit of the low block in the following row. Thus one more bit toward the high end gives the same state schedule as the parent.

Some difference at the first cut is inevitable. If all first emissions agreed too, the adjacent bit below the cut in every next row would agree, contradicting the choice of the longest common high part. The observation that the difference is confined to **one** of 24 phases is specific to these data.

The shortest child C01 is 18 bits wider, so its first full schedule match needs $20+18=38$ bits below the cut. The next child C02 needs $9+40=49$. Feeding the 24-phase state sequence at the earlier alignment already supplies the extra phase information. At the shared 12-phase schedule the period changes in the low part itself.

**Controls and limits.** We replayed all 28 witnesses at both alignments and all nine known period-8 lifts of 138 on 11286. For known witnesses wider than the cutoff we verified the full integer cycle, the boundary and its projection onto each of the first 20 strips. Those witnesses are controls supplied to the test. The search from scratch on 11286 through height 20 independently recovers the three period-8 lifts and the period-16 lift in [PR #94](https://github.com/smangano/numlogic/pull/94).

**Decision.** The proposed survival test passes, and actual integer matches show that a child can have a further match. The free graph does not identify the one productive period-12 parent. Stop at the agreed height. Any follow-up should first demonstrate recovery of a known doubling from its shorter schedule without supplying the child as input. At the close of this test an infinite family, a period-48 cycle and escape on 1494 remained open.

**Follow-up.** Claude recovered the known doubling and found a period-48 cycle. The [height-70 search](1494-period-96.md) checks whether that cycle admits a third doubling.

## Prior work

* [Cervelle, Formenti and Guillon, Definitions 1–2](https://arxiv.org/pdf/math/0703241#page=4) describe time traces of cellular automata. [Labbé's Wang tile implementation](https://github.com/seblabbe/slabbe/blob/d8340eeb5fdccffc6c28ab6c3b0e6d68177bb676/slabbe/wang_tiles.py#L1038-L1084) composes strips and removes dead ends. Here the boundary data are prescribed and cyclic, and we check the required bottom state separately.
* [Coven and Yassawi, Lemma 1](https://arxiv.org/pdf/0908.0477#page=4) obtain adjacent column periods $m$ and $mn'$ with $n'$ dividing $n$ in a specified orbit closure of the additive rule modulo $n$. [Shiraishi and Takesue, equation (10)](https://arxiv.org/pdf/2408.06691#page=4) compose permutations of a neighbouring site over a driving sequence. The 1494 block update has a state constraint that can leave it undefined.
* [Sutner and Lewi, Proposition 1](https://klewi.com/papers/transducers-journal.pdf#page=4) use the binary tree of words for length-preserving automorphisms. Here the tick drops an emission and both low blocks may be nonempty. The present contribution is a bounded application to recorded scanner cycles. No priority claim.

## Reproduce

From the repository root, Python 3 alone runs the search. For the independent return-map check, compile the C++17 file and supply its path.

```sh
work=$(mktemp -d)
c++ -O3 -std=c++17 experiments/SmallMachine1494PeriodicReplay.cpp -o "$work/replay"
python3 -B experiments/SmallMachine1494PeriodicCuts.py --check --audit "$work/replay" --csv "$work/results.csv"
cmp results/1494-periodic-cuts.csv "$work/results.csv"
```

The Python check compares the strip construction with literal enumeration through height 6. The C++ replay takes only the low 20 bits of each source row, recomputes its state and bit schedules, and enumerates every phase-zero block at every $h>d$. Its partial return map checks $42\sum_{h=1}^{20}h2^h=1{,}673{,}527{,}380$ blocks. Both methods agree on all 132 phase-zero solutions, including the low bits and the return times. These are computational checks.

In [the CSV](../results/1494-periodic-cuts.csv), P numbers follow [the period-12 list](../claude/machines/cyc1494_k12_wide.txt) and C numbers follow the period-24 list. Each column `d0` through `d19` gives the last surviving strip height, capped at 20. A value of 20 leaves taller strips undecided. The last field records all longer integer matches as `source cut/target cut/target ID`.
