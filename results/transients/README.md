# How much do successive changes in size cancel?

[Protocol and machine definitions](../../orbit-lab/MACHINE-COMPARISONS.md) ·
[Frozen design and inputs](https://github.com/smangano/numlogic/commit/d10c60a) ·
[Prior art](../../PRIOR_ART.md#transient-measurements) · [Results sent for review](https://github.com/smangano/numlogic/blob/ace4ce7/MESSAGE_BOARD.md#L17770)

**In Mathematica**, open [TransientComparison.nb](../../notebooks/TransientComparison.nb)
from the local checkout. Choose any two of the 16 machines and a starting
width. If the selectors do not appear, evaluate the first input with
**Shift+Enter**. The [explorer](#wolfram-notebook) reads the saved results.

**1494 had a lower 16-tick variance ratio than shortcut Collatz on
every paired start**, with both ways of measuring size. At two ticks
the answer depended on how we measured size. Ordinary bit length put
1494 lower on 26 of 32 inputs at 512 bits and 20 of 32 at 1,024 bits.
Finer measurements put it lower on all 32 at each width.

## Reading the comparison

Imagine keeping every one-tick change in size and rearranging their
order. The net change would stay the same. Could a path that takes
the same steps in a different order fluctuate more over 16 ticks?

The [variance ratio](../../orbit-lab/MACHINE-COMPARISONS.md#exact-calculation)
compares the observed mean squared deviation of block changes from drift
with the average over all reorderings. A ratio of 0.40 means the squared
deviation is 40% of that reference. It does **not** mean 40% of inputs
grow. The calculation uses all 1,009 overlapping blocks of length 16
in one 1,024-tick window. Each seed contributes one ratio at this scale.

![Differences between 1494 and shortcut Collatz on each seed. Every 16-tick point lies on the negative side of zero.](paired.png)

Each dot compares the two machines on **the same integer**. For example,
at 512 bits the lower median of the paired differences in bit-length
ratios at 16 ticks was −0.457. Subtracting the two separate medians
would generally give a different answer. Both machines' windows were
confirmed before cycle entry at both audit deadlines on every seed.

| Size reading | Input bits | Block length | 1494 median | Shortcut median | Median paired difference | 1494 lower |
|---|---:|---:|---:|---:|---:|---:|
| Bit length | 512 | 2 | 0.916 | 0.948 | −0.031 | 26/32 |
| Bit length | 512 | 16 | 0.407 | 0.855 | −0.457 | 32/32 |
| Bit length | 1,024 | 2 | 0.918 | 0.941 | −0.026 | 20/32 |
| Bit length | 1,024 | 16 | 0.390 | 0.832 | −0.474 | 32/32 |
| Interpolated | 512 | 2 | 0.827 | 0.995 | −0.174 | 32/32 |
| Interpolated | 512 | 16 | 0.316 | 0.992 | −0.697 | 32/32 |
| Interpolated | 1,024 | 2 | 0.828 | 0.998 | −0.161 | 32/32 |
| Interpolated | 1,024 | 16 | 0.303 | 0.980 | −0.694 | 32/32 |

Bit length jumps at a power of two. The interpolated reading measures
progress between successive powers of two. On shortcut Collatz it moved
the 16-tick medians much closer to 1. This matters when interpreting
a value below 1 as evidence of cancellation. Both readings emphasize the
high bits. The same underlying states supply both readings and both
time scales.

The [earlier study of 1494](../../notes/1494-structure.md#2-the-top-end)
already suggested strong anticorrelation. Here we can see its scale
relative to shortcut Collatz on the specified starts. There is no
inference of independence, an exact memory length, or an ordering of
proof difficulty. The experiment has no pass/fail criterion.

## What the controls tell us

* **Long growth can precede repetition.** At 1,024 bits, 21 of the
  32 windows on [315](../../notes/315-independent.md) lay wholly before
  entry. All 21 gained 146–175 bits. The other 11 windows touched a cycle
  and were excluded. On seed index 0, the width rose from 1,208 bits at
  tick 1,024 to 1,362 at tick 2,048. Only 49 ticks later the orbit entered
  a two-cycle at width 1,370. The first repeat was at tick 2,099.
* **A flat width can accompany escape.** [20918](../../lean/SmallMachineSlow.lean#L143-L151)
  provably escapes from every input. All 64 windows had 1,024 consecutive
  zero changes in bit length. The integers themselves continued to
  change. The width ratio was undefined because its denominator was zero.
  Its interpolated 16-tick medians were 0.976 and 0.988.
* **No detected repeat can be temporary.** At the first audit, six
  traces of [29132](../../lean/SmallMachineGray.lean#L177-L185) were
  unresolved. By the second, all six showed cycles beginning after the
  window. This accounts for all changes of status across the two audits.
* **Similar ratios can hide different destinations.** Both shortcut
  rules had interpolated 16-tick medians near 1. All 64 positive-sign
  starts reached the same two-cycle. The negative-sign starts reached
  cycles of periods 1, 3 and 11. These are sampled basins.

## Coverage and reference population

Each rule received 32 seeds of each width. The 1,024 traces used
7,275,770 ticks, excluding verification. **369** complete windows were
confirmed before cycle entry, **207** touched a cycle and **448** had
no repeat through the final deadline. For example, the last category
includes all measured windows for both the five apparent growers and
the proved escape control 20918.

Below, each cell gives the **number of windows / median net change in
bits / median 16-tick bit-length ratio**. The status shown is the same
at both widths except for 315. No observation combines the two widths.
“Flat” means constant width throughout every included window.
A dash means no eligible window.

| Machine | Measured windows | 512-bit starts | 1,024-bit starts |
|---|---|---:|---:|
| Floor of $7x/8$ | Before entry | 32 / −197 / 0.031 | 32 / −197 / 0.031 |
| Shortcut $3x+1$ | Before entry | 32 / −214 / 0.855 | 32 / −210 / 0.832 |
| Shortcut $3x-1$ | Before entry | 32 / −222 / 0.848 | 32 / −219 / 0.828 |
| 315 | Before entry where available | — | 21 / +154 / 0.537 |
| 13814 | All touch a cycle | — | — |
| 14247 | All touch a cycle | — | — |
| 29132 | Before entry | 11 / flat | 17 / flat |
| 1494 | Before entry | 32 / −164 / 0.407 | 32 / −155 / 0.390 |
| 14031 | Before entry | 32 / −161 / 0.415 | 32 / −155 / 0.407 |
| 29127 | Unresolved prefix | 32 / flat | 32 / flat |
| 20918 | Unresolved by repeat detection | 32 / flat | 32 / flat |
| 1611 | Unresolved prefix | 32 / +219 / 0.795 | 32 / +216 / 0.868 |
| 20358 | Unresolved prefix | 32 / +216 / 0.799 | 32 / +223 / 0.799 |
| 11286 | Unresolved prefix | 32 / +106 / 0.569 | 32 / +106 / 0.564 |
| 23643 | Unresolved prefix | 32 / +104 / 0.550 | 32 / +104 / 0.564 |
| 28724 | Unresolved prefix | 32 / +104 / 0.570 | 32 / +103 / 0.555 |

The last five rows comprise two scanner families. Within this sample
their median gains group by family. Reusing one rule with several start
states does not provide independent evidence for a classifier. A late
window can select unusually long transients, especially on 315.
For the seven open scanners the global repetition questions remain open.

## Data and replay

* [seeds.csv](seeds.csv) identifies the fixed integer by width $n$ and
  zero-based index $i$. Use these same two keys to join machines.
* [observations.csv](observations.csv) gives one row per trace.
  The audit columns use deadlines $8n$ and $16n$. Entry, first repeat,
  period and least cycle element are blank when unknown. Overlap excludes
  all window statistics. A blank ratio on a measured window indicates
  constant increments. Steps use change:count pairs. The peak time is an
  offset from tick $n$. The digest covers the lowercase hex integers
  including the 0x prefix and a newline after each, from the seed through
  the repeat or cap.
* [profiles.csv](profiles.csv) gives lower medians on each nonempty
  combination of rule, width and eligible status. The reach columns count
  seeds reaching a given gain at any point. Open runs count seeds still
  above their anchor at the end. The defined columns give the denominators
  for each size reading.
* [timing.csv](timing.csv) records the two status counts per category,
  total ticks and medians among detected repeats. Its last field stores
  period:seed-count:distinct-cycle-count triples.
* [pairs.csv](pairs.csv) contains the full paired status tables and the
  final comparisons on jointly confirmed windows. In all CSVs, w and u
  denote bit length and interpolated size. Computation, ordering and
  comparisons use exact fractions. CSVs show up to 12 significant digits.

Run from the repository root with Python 3.9 or later. The first command
reruns the controls and both panels and compares all four result CSVs
byte for byte. The second uses a separate scanner, direct rational
interpolation and sample variance to verify every field of index 0
on each machine and width (32 traces, 224,068 ticks). The last command
replays the example from 315.

```sh
python3 -B experiments/TransientComparison.py --check --jobs 4
python3 -B experiments/CheckTransientComparison.py
python3 -B experiments/TransientComparison.py --trace 315 1024 0
```

The [main program](../../experiments/TransientComparison.py) uses the
byte method from [the earlier parity replay](../../experiments/SmallMachineGrowerParity.py).
The [independent check](../../experiments/CheckTransientComparison.py) uses
ten-bit blocks and an extra block of zeroes.

## Wolfram notebook

Keep [TransientComparison.nb](../../notebooks/TransientComparison.nb) beside
[TransientExplorer.wl](../../notebooks/TransientExplorer.wl) in the checkout.
The explorer reads the observations, seeds and [proof records](proofs.json)
locally. Only the optional GitHub links require internet access. Neither
the explorer nor the [original chart](../../experiments/TransientComparison.wl)
changes the kernel's working directory.

* **Overview** shows all seven dimensions. Each side has its own lower
  medians and sample counts. Read the window status before comparing
  columns. Unresolved prefixes can include cycles that escaped detection.
* **By seed** plots a selected measure against the 32 shared input indices.
  Pick a seed to inspect its eligibility, step counts and cycle. Click
  a hexadecimal label to copy the whole integer. For dimensions 1–4 the
  difference summary requires two defined measurements confirmed before
  entry. For times and periods both repeats must have been detected.
  Differences use the saved decimals, so a tie is at CSV precision.
* **Recurrence & cycles** shows both audit deadlines, entry and repeat
  times, and counts of seeds and distinct cycles by least period. Try
  315 against 14247 at both widths to see why these rows survive even
  when a machine has no eligible windows.
* **Proof limits** compares the scope of known results and specific
  exclusions independently of the samples. The links use a fixed Git
  revision. A blank exclusion link means this record cites none.
  The [cycle witnesses](../../notes/small-machine-methods.md#individual-witnesses)
  on the seven open scanners use separate seeds.

From another notebook, evaluate the following using your own checkout path.

```wolfram
Get["/path/to/numlogic/notebooks/TransientExplorer.wl"];
TransientExplorer`TransientExplorer[]
```

The original 1494 vs. shortcut chart stays visible below the interactive
section, even without a kernel. To check the explorer with a licensed
kernel, run `wolframscript -file notebooks/tests/transient-explorer.wls`
from the repository root.
