# Parity on five long orbits

22 December 2026 · [Fixed plan](https://github.com/smangano/numlogic/blob/df80b37/MESSAGE_BOARD.md#L13100) · [Python replay](../experiments/SmallMachineGrowerParity.py) · [Wolfram check and plot](../experiments/SmallMachineGrowerParity.wls)

**The single parity bit held up well on 94,208 fresh ticks per machine.**
Of 50 individual NIST scores, one fell below 0.01. Eight of 640 lag
comparisons did so. None crossed the threshold set for the full comparison.
The runs and lag-one flags on 11286 reflect the same extra alternations.

## Sample

For each [earlier orbit](https://github.com/smangano/numlogic/blob/8c901dd/MESSAGE_BOARD.md#L11797),
record $x_t\bmod 2$ before the next tick, without truncating $x_t$.
The [short test](grower-low-words.md) used ticks 1,024–5,119. The new
window uses ticks **5,120–99,327 inclusive**, 23 times as many observations
and no overlap. The replay continues to tick 100,000 to check the five
published widths. Nonoverlapping windows of one deterministic orbit need
not be independent.

| Machine | Seed | Verified width at tick 100,000 |
|---:|---:|---:|
| 11286 | 11 | 10,290 |
| 23643 | 4 | 10,198 |
| 28724 | 2 | 10,352 |
| 1611 | 4 | 21,744 |
| 20358 | 10 | 21,554 |

The comparison stream MT uses the low bit of each successive 32-bit draw
from Python's Mersenne Twister with seed 14247, skipping the 4,096 draws
used earlier. It is a separate reference, excluded from the 690 grower tests.

## Results

A pass here means an individual p-value of at least 0.01. The last two
columns identify the spacing giving the smallest two-sided p-value
among lags 1–128.

| Machine | Ones | Ones % | NIST scores passing / 10 | Lag flags / 128 | Strongest lag | Lag p |
|:---|---:|---:|---:|---:|---:|---:|
| 11286 | 47142 | 50.040 | 9 | 4 | 116 | 0.000776 |
| 23643 | 47073 | 49.967 | 10 | 2 | 95 | 0.006302 |
| 28724 | 46883 | 49.765 | 10 | 1 | 59 | 0.009662 |
| 1611 | 46962 | 49.849 | 10 | 1 | 86 | 0.007744 |
| 20358 | 47311 | 50.220 | 10 | 0 | 86 | 0.015167 |
| MT | 47149 | 50.048 | 10 | 3 | 38 | 0.001899 |

The most noticeable result is 11286. It has 47,549 runs compared with a
reference of about 47,104. Adjacent bits differ 50.472% of the time.
The largest lag discrepancy is also on 11286. At spacing 116, 50.548%
of pairs differ. These small departures were selected from many comparisons.

**Follow-up on 11286, seed 11.** Neither excess persisted in
[Claude's separate check](https://github.com/smangano/numlogic/blob/b3fa7d1/claude/review/checks/grower_parity.py#L47-L68)
on ticks 100,000–194,207. Adjacent bits differed 49.984% of the time and
bits 116 ticks apart differed 49.909%. This follow-up checked just these
two mismatch rates on a later segment of the same orbit.

![Lag p-values by machine. Eight individual grower flags and three control flags, all below the plotted height of the corrected threshold.](../results/grower-parity-lags.png)

Bar height is $-\log_{10}p$. Orange indicates $p<0.01$ and the solid
line marks $0.05/690\approx0.00007246$. We fixed this
[Bonferroni threshold](https://www.itl.nist.gov/div898/handbook/prc/section4/prc473.htm)
before reading the results. The union bound requires no independence
among the comparisons. The NIST p-values use statistical approximations.
Under a well-calibrated independent-bit reference, about 6.9 individual
flags are expected on average across 690 checks. The tests overlap,
so we do not model the flag count as a binomial draw.

### Individual NIST scores

We applied eight tests from [SP 800-22 Rev. 1a](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=906762),
§§2.1–2.5 and 2.11–2.13. Serial and cumulative sums each return two
p-values. Balance measures overall bias. Block frequency uses 64 blocks
of 1,472 bits. Runs counts alternations plus one. Longest run counts the
longest streak of ones in each 128-bit block. Rank uses 92 binary matrices
of size 32 by 32. Serial compares circular word counts at lengths 12, 11
and 10. Approximate entropy compares lengths 8 and 9. The last two
columns measure the largest cumulative imbalance in either reading direction.

| Machine | Balance | Block | Runs | Longest | Rank | Serial 1 | Serial 2 | Approx. entropy | Sums forward | Sums reverse |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 11286 | 0.804436 | 0.056755 | 0.003733 | 0.896886 | 0.722133 | 0.147920 | 0.085709 | 0.094643 | 0.976082 | 0.810520 |
| 23643 | 0.839918 | 0.456800 | 0.973903 | 0.862382 | 0.574968 | 0.816953 | 0.320391 | 0.995757 | 0.792824 | 0.605362 |
| 28724 | 0.149852 | 0.044200 | 0.243354 | 0.391111 | 0.983520 | 0.676482 | 0.798290 | 0.106356 | 0.274719 | 0.190585 |
| 1611 | 0.354819 | 0.786569 | 0.356267 | 0.554250 | 0.334573 | 0.347265 | 0.765433 | 0.764028 | 0.614192 | 0.112470 |
| 20358 | 0.177392 | 0.560871 | 0.549238 | 0.860952 | 0.093930 | 0.188110 | 0.388716 | 0.065077 | 0.043247 | 0.328280 |
| MT | 0.769351 | 0.785406 | 0.896090 | 0.819566 | 0.109978 | 0.500181 | 0.537828 | 0.353138 | 0.677270 | 0.928296 |

The [official NIST STS 2.1.2 source](https://csrc.nist.gov/Projects/random-bit-generation/Documentation-and-Software)
gave the same 60 scores to six decimal places using the same six records
and test parameters. This is a subset of the suite. For example, the
NIST update of 27 April 2010 recommends one million bits for the spectral
test, so it is excluded.

### Spacing between observations

At lag $d$ count disagreements between each bit and the bit $d$ ticks
later, without wrapping. See [Menezes, van Oorschot and Vanstone,
§5.4.4(v), equation 5.5](https://cacr.uwaterloo.ca/hac/about/chap5.pdf#page=16).
For independent fair bits, the first $d$ bits and the $N-d$ pairwise
XORs determine the original string uniquely by forward substitution.
They are therefore uniform over all $N$-bit strings. Each fixed lag
count has a binomial law with $N-d$ trials and probability one half.
We use two-sided binomial tails. The Wolfram check reproduces the 768
p-values including the control within $4\times10^{-10}$.

| Machine | Lags with p below 0.01 | Disagreements at strongest lag | Pairs at that lag |
|:---|:---|---:|---:|
| 11286 | 1, 76, 94, 116 | 47562 | 94092 |
| 23643 | 23, 95 | 46637 | 94113 |
| 28724 | 59 | 46677 | 94149 |
| 1611 | 86 | 47470 | 94122 |
| 20358 | none | 47434 | 94122 |
| MT | 10, 38, 42 | 46608 | 94170 |

## Interpretation and limits

The old four-bit transition plot showed only two possible next words per
current word. A single bit has only two possible successors to begin with,
so that particular obstruction vanishes. These time-series tests look for
other regularities. The [parity recovery theorem](parity-recovery-review.md#why-a-longer-parity-record-cannot-break-the-tie)
concerns a distribution over starting values. It does not supply a
randomness theorem for any of these specific trajectories.

These are five preselected seeds and just two underlying scan rules.
The observations do not settle independence, normality, unpredictability,
growth or eventual repetition. We stopped at the predeclared window.

## Reproduction

```sh
python3 -B experiments/SmallMachineGrowerParity.py --verify
python3 -B experiments/SmallMachineGrowerParity.py --records > /tmp/parity-records.txt
python3 -B experiments/SmallMachineGrowerParity.py --lags > /tmp/parity-lags.csv
wolframscript -file experiments/SmallMachineGrowerParity.wls /tmp/parity-lags.csv results/grower-parity-lags.png
```

The first command reproduces and checks all three result tables using
only Python. The second emits one ASCII bit string per row in the table
order with LF endings. The last two regenerate the graphic.

- Records SHA-256 `1f1be190e27a2b42d623f738aca064e9cd26bbacedbbce0e1018bb2d529a3efd`
- [Official source ZIP](https://csrc.nist.gov/CSRC/media/Projects/Random-Bit-Generation/documents/sts-2_1_2.zip) SHA-256 `0238d2f1d26e120e3cc748ed2d4c674cdc636de37fc4027c76cc2a394fff9157`
