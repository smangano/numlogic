# How random do the growers' low bits look?

22 December 2026 · [Test code](../experiments/SmallMachineLowWords.py) · [Scope](https://github.com/smangano/numlogic/blob/8688a3f/MESSAGE_BOARD.md#L13084)

**Each of the five orbits looks balanced. Every one of them uses just
32 of the 256 possible transitions between four-bit values.** The distinction
is between the distribution within a sample and the information supplied
by another tick.

![Transition grids for the five growing orbits and a Mersenne Twister control. Each grower fills two squares in every column. The control fills all 256.](../results/grower-low-words.png)

Each axis is the low four bits, interpreted as an integer. Each panel
uses 2,048 disjoint pairs of successive ticks. Color indicates presence,
regardless of frequency. For example, on 11286, a value ending in four
zero bits can only be followed by a low nibble of 0 or 8.

## How much can change independently?

A tick scans from the low end, emits a bit per input bit and drops the
first emission. If you know the first $w$ bits now, you can run that
much of the scan. After deletion, **the lowest $w-1$ bits of the next
word are completely determined**. Only the top bit of that window
can depend on the unseen input. See [scan_mod](../lean/SmallMachineFactors.lean#L229-L245).
These predictable bits can change value.

For these five scanners each state emits opposite bits on inputs 0 and
1. Both possible next top bits occur over unrestricted inputs. For $w=4$
there are therefore $16\times 2=32$ possible pairs. The samples realize
all 32. For $w=32$ there are still just two possible successors per
current word, out of $2^{32}$ candidates.

Over $T$ consecutive words the entire record is determined by $w+T-1$
low bits of the starting state. In particular the 131,072 recorded bits
of the 32-bit test depend on at most 4,127 such bits. With a known seed
and rule, every bit is determined. This is a bound on the possible
records over different starting states. It does not assert that a
fixed orbit supplies one independent random bit per step. See the
[earlier distinction between a time series and sampling many seeds](parity-recovery-review.md#why-a-longer-parity-record-cannot-break-the-tie).

## Sample and scores

Use the [five existing witnesses](../claude/review/table-reading/reversible.py#L70-L77)
11286 from 11, 23643 from 4, 28724 from 2, 1611 from 4 and 20358 from 10.
These are selected long trajectories from only two scan rules. There is
no proof that they escape. Iterate the full integer, observing ticks
1,024 through 5,119 inclusive. All sampled states have at least 32 bits,
and no full state repeats within a sample. Concatenate the low 16 or 32
bits of each state, least significant first, retaining zeros. The MT row
uses 4,096 32-bit draws from Python's Mersenne Twister with seed 14247.
The one-bit rows use just the least significant bit of each word.

These are four tests from [NIST SP 800-22 Rev. 1a, §§2.1–2.3 and 2.5](https://nvlpubs.nist.gov/nistpubs/legacy/sp/nistspecialpublication800-22r1a.pdf#page=24).
**Bold** marks a nominal rejection at $p<0.01$. The scores are individual
p-values. The samples at different widths overlap, and a larger p-value
does not mean more randomness. This small check uses no aggregate
significance claim.

- **Balance** tests the overall count of ones. **Block** tests the
  count within 64 equal blocks, each containing 64 consecutive words.
- **Runs** tests the number of uninterrupted runs of like bits.
- **Rank** groups bits in disjoint 32 by 32 binary matrices. The final
  column counts matrices of rank 32, 31 and at most 30. The one-bit
  record is shorter than the recommended 38,912 bits for this test.
  The p-values use the standard chi-square approximation, including
  in the extreme tails.

| Machine | Bits | Ones % | Balance | Block | Runs | Rank | Rank counts |
|:---|---:|---:|---:|---:|---:|---:|---:|
| 11286 | 16 | 50.298 | 0.12765 | **1.7375e-09** | 0.64954 | **1.764e-09** | 0/42/22 |
| 23643 | 16 | 49.884 | 0.55268 | **2.09e-07** | 0.2418 | **7.9909e-91** | 0/0/64 |
| 28724 | 16 | 49.715 | 0.14403 | **7.9648e-10** | 0.071197 | 0.98215 | 18/37/9 |
| 1611 | 16 | 49.799 | 0.30242 | 0.98704 | 0.56598 | **7.9909e-91** | 0/0/64 |
| 20358 | 16 | 50.240 | 0.21999 | 0.9919 | 0.68597 | **7.9909e-91** | 0/0/64 |
| MT | 16 | 49.927 | 0.70766 | 0.20993 | 0.17385 | 0.3148 | 13/41/10 |
| 11286 | 32 | 49.958 | 0.76125 | **8.5134e-07** | 0.9162 | 0.17121 | 44/73/11 |
| 23643 | 32 | 49.981 | 0.89016 | **9.2417e-15** | 0.58069 | 0.016643 | 32/88/8 |
| 28724 | 32 | 49.934 | 0.63079 | **0.00025444** | 0.064314 | 0.85915 | 38/75/15 |
| 1611 | 32 | 49.886 | 0.41044 | 0.9987 | 0.70168 | 0.018067 | 34/66/28 |
| 20358 | 32 | 50.138 | 0.31736 | 0.99526 | 0.79727 | 0.70776 | 39/75/14 |
| MT | 32 | 49.924 | 0.58445 | 0.18413 | 0.59914 | 0.45633 | 32/75/21 |
| 11286 | 1 | 52.002 | 0.010392 | 0.82239 | 0.57921 | — | — |
| 23643 | 1 | 50.488 | 0.53197 | 0.37048 | 0.15228 | — | — |
| 28724 | 1 | 51.318 | 0.091507 | 0.86172 | 0.29592 | — | — |
| 1611 | 1 | 50.317 | 0.68456 | 0.048962 | 0.99794 | — | — |
| 20358 | 1 | 49.756 | 0.75466 | 0.67899 | 0.21073 | — | — |
| MT | 1 | 49.683 | 0.68456 | 0.83039 | 0.38015 | — | — |

The first three machines have more variation in ones per block than
the independent-bit reference. For 1611 and 20358, the ones counts
across blocks fluctuate unusually little. The block test rejects large
deviations from half, so unusually small deviations can give scores
near 1. All 15 one-bit checks clear the threshold, narrowly for the
balance of 11286.

The [longer parity replay](grower-parity.md) tests the next 94,208 individual
bits per orbit with no overlap and compares 128 spacings between ticks.

### Why changing the packing changes the rank

With 16-bit output, a matrix row contains two consecutive words $x,y$.
Writing $x_0$ for the low bit, the first two scanner steps give the
following identities on every input.

| Machine | First bit of the second word |
|---|---|
| 11286, 1611, 20358 | $y_0=x_0\oplus x_1$ |
| 23643 | $y_0=x_1$ |
| 28724 | $y_0=1\oplus x_0\oplus x_1$ |

The first two rows force linear dependence among columns. This explains
why those four machines never give full rank with this packing. It
does not by itself explain every rank below 31. On 28724 the constant
one changes the equation to an affine relation, which permits full
rank. At 32 bits the two consecutive words occupy **different rows**,
so this particular column argument no longer applies. The orbit has
the same dependence regardless of how we pack it.

### Serial test

For independent uniform four-bit values, the expected count is 8
per square. The ordinary Pearson statistic on the 256 squares has
255 degrees of freedom under the usual large-sample approximation.
See the [TestU01 guide, non-overlapping serial test, PDF pp. 102 and 115](https://simul.iro.umontreal.ca/testu01/guideshorttestu01.pdf#page=102).
We computed the statistic directly.

| Machine | Occupied squares | Chi-square |
|---|---:|---:|
| 11286 | 32 | 14691.75 |
| 23643 | 32 | 14467.0 |
| 28724 | 32 | 14583.5 |
| 1611 | 32 | 14491.75 |
| 20358 | 32 | 14574.25 |
| MT | 256 | 236.5 |

Even without an approximation, independent fair words would put all
2,048 disjoint pairs inside a given scanner's pre-specified set of 32
squares with probability $(32/256)^{2048}=2^{-6144}$.

## Reproduction

```sh
python3 -B experiments/SmallMachineLowWords.py
python3 -B experiments/SmallMachineLowWords.py --pairs > /tmp/grower-pairs.csv
wolframscript -file experiments/SmallMachineLowWords.wls /tmp/grower-pairs.csv results/grower-low-words.png
```

Only the [plot](../experiments/SmallMachineLowWords.wls) requires Wolfram.
The Python script checks the NIST worked examples, using the unrounded
rank probabilities from [STS 2.1.2, src/rank.c](https://csrc.nist.gov/projects/random-bit-generation/documentation-and-software).
It verifies the predicted prefix at each adjacent pair for widths
4, 16 and 32. No full battery or second-level pass-rate test was run.
