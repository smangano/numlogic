# How long until the remainder gets shorter on 13814?

23 December 2026 · [Experiment](../experiments/SmallMachine13814Returns.py) · [All counts and witnesses](../results/13814-width-returns.json) · [Reason for the test](https://github.com/smangano/numlogic/commit/57eb103)

**A 68-bit remainder needs 126 ticks to lose its first bit of width, even though it acquires its first additional permanent block at tick 68.** This refutes two tempting extrapolations from the small data. The first drop or ending need not occur within $n+32$ ticks or within four removals. The [Lean theorem about the next event](https://github.com/smangano/numlogic/blob/aba2338/lean/SmallMachine13814Wait.lean) survives both observations.

## Two clocks

Use the [phase and digit table](13814-synchronization.md#how-to-recognize-a-permanent-block). Start at a cut, with phase $i$ and current remainder $u$ of width $n$. Tick zero counts.

- **Next event.** Stop the first clock when an extension is available or the actual remainder is an exact ending.
- **First drop or ending.** Stop the second clock when the current remainder has fewer than $n$ bits or is an exact ending. Measure after every ordinary tick and after each removal. A removal divides the remainder by 32 rounding down, changes the phase and costs zero ticks. Keep the original threshold $n$ throughout this measurement.

The second clock can stop between any two removals. If it always stopped, induction on width would give termination, since a smaller remainder is a new instance at its current phase. This requires a statement for every phase and every remainder. Each pair is possible already at the initial base cut of $P_i+32u$.

## Two denominators

The experiment visits every cut, including simultaneous cuts, on the **522,240 seeds** of widths 12–19. It also starts directly at every phase with every remainder from 0 through $2^{19}-1$. The two samples overlap. A small seed can produce a large remainder, and starting with a 19-bit remainder can require a 24-bit seed.

| Starts | Observations | Ending before drop | Ending and drop together | Drop before ending |
|---|---:|---:|---:|---:|
| Cuts from seeds | 1,816,837 | 281,389 | 286,385 | 1,249,063 |
| All pairs through 19 remainder bits | 3,145,728 | 21 | 121 | 3,145,586 |

The first row covers 109,791 distinct pairs, counting each observation at a cut in the totals. Both rows include starts that are already endings. The second row gives the following maxima by **initial remainder width**. Different columns can have different witnesses.

| Bits | Ticks to next event | Ticks to first drop or ending | Removals up to first drop or ending |
|---:|---:|---:|---:|
| 12 | 17 | 29 | 4 |
| 13 | 18 | 30 | 4 |
| 14 | 19 | 25 | 3 |
| 15 | 20 | 26 | 3 |
| 16 | 20 | 33 | 4 |
| 17 | 20 | 30 | 3 |
| 18 | 21 | 34 | 4 |
| 19 | 22 | 31 | 4 |

The largest observed excess over $n$ for the second clock was 17 in both surveys. Even the earlier [counterexample 73737](13814-synchronization.md#where-three-extension-descent-fails) reaches a shorter remainder at tick 29 from its initial 12-bit remainder $2304=9\cdot 2^8$.

## A single larger witness

Keep that phase and replace eight trailing zeros by 64. The new remainder is $9\cdot2^{64}$ at phase 3. The full seed is

$$
x=P_3+32(9\cdot 2^{64})=5\,312\,662\,293\,228\,350\,865\,417.
$$

The script follows the full integer to the first repeated value, parses its blocks at every tick and checks the drop time independently using the phase recurrence.

| Tick | Permanent blocks including P | Remainder width | Observation |
|---:|---:|---:|---|
| 0 | 1 | 68 | Initial cut |
| 60 | 1 | 128 | No removal yet |
| 68 | 2 | 128 | First W removed |
| 83 | 5 | 109 | Four removals so far |
| 100 | 8 | 94 | Still wider at $n+32$ |
| 123 | 13 | 68 | Back to the initial width |
| 126 | 13 | 67 | First strict drop, between removals |
| 183 | 25 | 0 | First entry into a six-cycle |

The 24 W removals occur at ticks $68,73,\ldots,183$. The final cycle has maximum width 126. Its length is six. This is a large transient followed by repetition.

## Scope and stopping decision

The checked example rules out a first-drop deadline $n+c$ for $c<58$. It leaves larger constants and bounds with a larger coefficient on $n$ undecided. A [possible obstruction for arbitrary fixed constants](https://github.com/smangano/numlogic/commit/b326551) awaits independent review. Stop the size sweep here. No seed in this report establishes infinite acquisition, and the data give no all-width upper bound.

## Reproduce

Run from the repository root with Python 3.10 or later. An incomplete observation aborts the run. The two sweeps count every start and do not discard slow cases.

```sh
out=$(mktemp)
python3 -B experiments/SmallMachine13814Returns.py > "$out" && cmp "$out" results/13814-width-returns.json
```

The JSON arrays named `longest` and `max_excess` give the maximum, phase and starting remainder. Each `event_rows` entry for the larger example gives the tick, the block removed, the new phase and the new remainder width.
