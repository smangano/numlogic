# All 49 sampled rules reach zero on every ring

**Lean verifies the exact extinction times.** Of the 49 distinct nonlinear two-bit rules left by the [sample through width seven](../notes/one-and-cutoff.md#one-and-two-bits-per-cell), 48 die within two ticks. Trial 213 dies within five. These bounds hold for every initial state on every finite ring and on the infinite line. A four-cell ring already attains the worst case for each rule.

| Rules | Why activity stops | Worst case |
|---|---|---:|
| All except 213 | Only two symbols can remain after one step. Every triple of those symbols produces zero. | 2 ticks |
| 213 | Every surviving bit requires a fresh loss at one of two nearby positions. Each position can supply it only once. | 5 ticks |

The [full list](../experiments/OneAndRings.txt) contains one line per distinct table. A label is the one-based trial number in part 6 of [Claude’s experiment](../claude/review/checks/one_and_rings.py). Commas mark repeated draws. The 64 digits give the outputs for triples from 000 to 333 in base four. Each digit encodes two bits $(x,y)$ as $2x+y$.

## The two-tick proof

For each of the 48 rules, choose the nonzero digit $v$ that occurs in its output table. Every output is either $0$ or $v$. Check the eight triples with entries in that pair. Each gives $0$. After one tick every neighborhood is one of those eight triples, regardless of how many cells there are. A nonzero entry in the original table shows one tick is insufficient.

For example, trial 54 outputs only 0 and 1, so the high bit disappears immediately. Every term in its low-bit formula needs a high bit from the preceding row. Those terms all vanish on tick two.

## Why trial 213 lasts longer

Let $p=x_L\oplus x_C\oplus x_R$ be the parity of the three high bits. The output at the center is

$$
(x',y')=(y_R(1-p),\ y_R p).
$$

Every low bit moves one place left. If $p=1$ it remains a low bit. Otherwise it becomes a high bit for one tick. No new low bit can be created along that path.

Here is a trajectory at width four. The final column follows the motion by rotating the displayed ring right by one additional place on each row.

| Tick | Ring | Moving view |
|---:|:---:|:---:|
| 0 | 3113 | 3113 |
| 1 | 2112 | 2211 |
| 2 | 2100 | 0021 |
| 3 | 1000 | 0001 |
| 4 | 0002 | 0002 |
| 5 | 0000 | 0000 |

In the moving view, digit 1 is a surviving low bit and digit 2 marks a low bit that has just disappeared. Look at the last column of digits in that view. Its low bit survives ticks two and three because a 2 appears first two places to its left, then one place to its left. Both opportunities have now been used.

**Proof.** In moving coordinates the parity at position $i$ uses high bits at $i-2,i-1,i$. From tick one onward, high and low bits cannot coexist at a position. A surviving low bit therefore needs a high bit at one of the two preceding positions on the preceding tick. At each position this can happen just once, when its low bit drops from one to zero. Survival through tick four would need three such events on ticks one, two and three. Two positions cannot supply three events. All low bits are gone by tick four, and the high bits clear one tick later. On a very short ring the positions may coincide, which only reduces the opportunities.

## What Lean checks

[OneAndRings.lean](../lean/OneAndRings.lean) loads the digit strings at elaboration. The kernel checks that the list contains 49 distinct tables, exactly one labeled 213, that the tables satisfy the indicated formulas or tests, and that each bound is sufficient and necessary. The site set may have any pair of mutually inverse neighbor maps. Taking the maps to be addition and subtraction of one modulo $N$ covers all $N\ge1$.

- `OneAndRings.all_die` proves the upper bounds for all times at or beyond the indicated tick.
- `OneAndRings.sharp` supplies a witness still nonzero one tick earlier for each table. `ring4` checks the neighbor maps.
- The axiom checks use only `propext`, `Classical.choice` and `Quot.sound` across both theorems. The final proof of trial 213 counts the available events directly.

The [Python audit](../experiments/OneAndRings.py) separately verifies which tables were sampled. It replays seed 6, all 1,500 draws, the width tests through seven, the grouping of 53 nonlinear survivors into 49 tables, the local tests and the four-cell trajectory. The final replay on `neo` used 128 worker processes. Lean does not certify the Python sampling procedure.

```sh
python3 -B experiments/OneAndRings.py --jobs 128
lean lean/OneAndRings.lean
```

This is a classification of the sample. The full two-bit cutoff is still unknown. For the wider question, see the [one-AND literature review](../notes/one-and-cutoff.md) and the [written bounds for the moving-bit subclass](../notes/one-and-moving-bit.md).
