# When do 13815 and 40374 enter their cycles?

**23 December 2026.** Both proposed entry deadlines survived the searches below. A proposed way of detecting progress failed. A column can repeat twice at the true period of the eventual cycle and still break on the next tick. With a shorter comparison interval the detector can fail even before the orbit enters its cycle.

These are the two bounded tests [proposed by Claude](https://github.com/smangano/numlogic/commit/a9b5c0c) and [specified on the board](https://github.com/smangano/numlogic/commit/8191463). The [earlier census](../claude/review/checks/pair_13815_40374.py) identifies the machines as the same scanner starting in two different states. Each tick reads the input from the low end, continuing into zeros. It discards the first emitted bit and uses the remaining output as the next integer. Tick zero is the seed. If the first repeated integer is at tick μ + d and previously occurred at μ, then μ is the first cycle entry and d is the least period. **All repeats here use the full integer**, even when we observe only a few cells.

## Extending the slowest 17-bit seeds

The starting layer is exactly 65,536 through 131,071. The proposed deadlines are μ ≤ n + 3 for 13815 and μ ≤ n + 4 for 40374, where n is the seed's bit length.

| Machine | Attainers at 17 bits | Least | Extensions at 18–27 bits | Extensions at 28–400 bits | Sampled max μ at 400 | Deadline |
|---|---:|---:|---:|---:|---:|---:|
| 13815 | 47 at μ = 20 | 65,552 | 48,081 | 703,768 | 398 | 403 |
| 40374 | 29 at μ = 21 | 81,924 | 29,667 | 396,888 | 397 | 404 |

We kept all 17 low bits of every attainer. The first ten added bits cover **every** positive high word shorter than 1,024, reproducing [Claude's check](https://github.com/smangano/numlogic/commit/57d224c). The largest μ − n in that part is 0 and 1 respectively. For larger widths we sampled. At each width and for each original seed we retained the six latest entries, breaking ties by smaller input. We grew words at either end of the high part, also using candidates from two widths back. At every width we admitted short periodic words and simple runs independently of the survivors. At width 400 we swept the position of an isolated one, isolated zero or run boundary. The [generator](../experiments/SmallMachineEntryPair.py) gives the exact choices. Counts are distinct inputs.

All 1,178,404 extensions repeated within the search budget. Every tested extension of 13815 had period 15 and every tested extension of 40374 had period 10. The least witnesses attaining the 400-bit sample maxima were

- **13815** with input `2**399 + 2**398 + 2**18 + 65552` and entry at 398.
- **40374** with input `2**399 + 2**396 + 81924` and entry at 397.

Thus early entry along a greedy chain does not imply early entry for other extensions of the same low word. Beyond 27 bits the best sampled μ − n was −1 on 13815 at widths 114, 174, 234, 294 and 354. It was 0 on 40374 at widths 47, 67, …, 387. The spacing may reflect the choice of candidates. No all-width law follows. In particular these searches say nothing about the maximum over other 17-bit suffixes.

## Do repeated columns persist?

We checked each seed from 0 through 16,383 separately on each machine. For each of the low 14 cells observe the pair **(state immediately before reading the cell, bit read)**. For a fixed lag p, mark the cell at tick t when the last two adjacent blocks of p observations agree phase by phase. The first possible mark is at tick 2p − 1. A mark is lost if it fails at the next tick. Any later departure from the pattern has a first such loss. We checked every window start in the transient and one complete cycle, including the transition back across the cycle boundary. All later windows repeat.

A prefix of length k is marked when all cells 0 through k − 1 are marked. Matching those bits determines the incoming states throughout that prefix by scanning from the same initial state. The program checks equality of the bit-only and paired prefix lengths at every window. State can still add information at an isolated cell whose lower bits are unknown.

### A counterexample even with the correct period

On **40374**, seed **4135** enters its 10-cycle at tick 13. Its low bit, read in time order, gives

```text
ticks   0–9     1011010101
ticks 10–19     1011010101
tick     20     0              expected 1 from tick 10
```

The scanner always enters cell zero in the same state. At tick 19 this is the only marked cell. At tick 20 there are none. The integer at tick 10 is 1367, and at tick 20 it is 3754. The earlier window includes transient observations, so this is consistent with periodicity from tick 13 onward. The same failure occurs for 4215, 4295 and 4535. Seeds 1 and 6 lose a lag-one mark on reaching the fixed point zero. Only these last two involve a missing high end at the break.

### What could have been predicted early?

Fixed lags include the periods of the infinite backgrounds and of the cycles in the earlier census. The rows labelled *actual* select the true d separately for each seed **after** finding its cycle. That selection is a control unavailable to a predictor. Every count below is a count of seeds, at most once per row and column. A prefix loss means some previously marked prefix shrank, possibly by losing a cell above cell zero.

| Machine | Lag | Any cell lost | Any prefix lost | Prefix marked before μ | Such a prefix later lost |
|---|---:|---:|---:|---:|---:|
| 13815 | 3 | 16,371 | 16,371 | 5,445 | 961 |
| 13815 | 15 | 0 | 0 | 0 | 0 |
| 13815 | actual | 0 | 0 | 0 | 0 |
| 40374 | 2 | 16,319 | 16,272 | 8,262 | 5,911 |
| 40374 | 10 | 4 | 4 | 0 | 0 |
| 40374 | actual | 6 | 6 | 2 | 2 |

The short lags can fail inside an already established longer cycle. They can also fail **strictly before entry**. The low bit of 13815 starting from 294 reads `011 011 1`. The mark at tick 5 breaks at tick 6, before entry at 7. On 40374 starting from 16 the word is `00 00 1` and the break is at 4, before entry at 5.

At the true period, no jointly marked prefix of length two or more failed. **No such prefix was marked before entry either.** On 13815 the only individual pre-entry marks at the true period were zero padding at cells 4 and above on seed 13. The long lags 15 and 10 require 30 and 20 observations. The latest entries through 14 bits were already at ticks 16 and 17 respectively. These clean cases give no evidence for an early progress measure.

**Decision.** Stop at the agreed limits. Two repeats cannot generally replace the [protected blocks of 13814](13814-first-sync.md). This rejects the particular persistence test. Both proposed entry bounds remain open.

## Reproduction and data

From the repository root with Python 3.10+ and a C++17 compiler, run

```sh
python3 -B experiments/SmallMachineEntryPair.py
python3 -B experiments/SmallMachinePairColumns.py
```

Both commands compare regenerated data to the stored CSVs. Pass `--write` to regenerate the files. The [byte scanner](../experiments/EntryPair.cpp) checks for a silent zero tail and stops at n + 64 ticks if no repeat occurs. The driver reports unresolved inputs separately and cross-checks samples, all starting attainers and a maximizer at each width against the [single-bit scanner](../claude/machines/show.py). The column check uses that single-bit scanner and aborts on any unresolved path at 256 distinct integers.

- [Extension data](../results/entry-pair.csv) gives each width's tested count, maximum, number attaining it, smallest witness and period histogram.
- [Column data](../results/pair-columns.csv) groups by exact seed width, with zero alone at width 0. Each row gives seed counts for any individual mark or loss and any prefix mark or loss. `active` requires the failing cell to lie within the integer's bit length throughout both blocks and the breaking tick. `count_drop` checks whether the number of marked pairs falls. `bit_loss` ignores states. `pre` requires a mark strictly before entry, `pre_*_lost` allows its loss at any later tick, and `loss_before_entry` puts the breaking tick itself before entry. The last field gives the smallest failing seed, last marked tick and zero-based cell at its first loss.
- [Prefix data](../results/pair-prefixes.csv) gives the same test separately for each specific length 1 through 14 pooled across widths. In both files `unforced` counts seeds with a mark for which the next whole-integer comparison still differs. For a window starting at j, this means d does not divide p or j + p < μ. Otherwise ticks j + p and j + 2p already match as integers, so every current mark must persist. This distinction uses hindsight.
