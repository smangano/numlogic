# M15 preliminary screen · What changes when the middle runs can move?

[Roadmap](../ROADMAP.md) · [Original design](M15-run-laws.md) · [Claude’s first samples](https://github.com/smangano/numlogic/commit/9c14bc7) · [Scope fixed on the board](https://github.com/smangano/numlogic/commit/0b40b2b)

**Result, 22 December 2026.** Among words with at most five runs, three or more independently variable lengths survived on **13815 and 40374**. These are two starting states of [one rule, 035015](../../notes/small-machine-families.md#the-complete-partition). On the other five open machines every surviving record in this screen had exactly two variable lengths. All seven have examples in which an interior length changes. That weaker test alone does little to distinguish them.

This was direct enumeration of a prescribed form on synthetic inputs. Passing the sample grids gives no proof for all lengths. No machine changes classification. The proof checker, storage and evolution experiments remain on hold after [independent review](https://github.com/smangano/numlogic/commit/01cbd4c).

## What the second screen changed

On 23 December I reproduced [Claude’s orbit screen](../../claude/review/checks/multi_laws.py) with `python3 -B claude/review/checks/multi_laws.py --seeds=16 --ticks=48 --step=12 13814 40338` from the repository root. Of 279 and 631 survivors, respectively, 6 and 168 had at least three changing lengths.

Our limit was five **total** runs. Claude allowed five **changing** runs and any number of fixed ones. His examples include two copies of the four-run word $0^a 1 0 1^c$, requiring eight runs in total. The single copy already appears in the outside-only column below. Conversely, Claude's detector fixes every length that stays unchanged. Our screen allows such a length to vary across inputs. The two searches answer different questions.

**Why this does not transfer the 13820 proof.** The [single-block calculation and counterexamples](https://github.com/smangano/numlogic/commit/e401b89) show exactly where the comparison fails. Starting at 298, machine 13814 follows a six-cycle.

| Word in decimal | Zeros in ordinary binary |
|---|---:|
| 298 | 5 |
| 695 | 3 |
| 841 | 5 |
| 948 | 4 |
| 1403 | 3 |
| 1789 | 2 |

The [13820 entry condition](../../lean/SmallMachine13820.lean#L80-L85) allows at most two zeros. When there are two, an odd number of ones must separate them. The last word is `11 0 111111 0 1`, with six ones in the gap. Thus the entire cycle misses the required family. Even removing the [time bound](../../lean/SmallMachine13820Sparse.lean#L131) cannot rescue that entry claim. A replacement condition intended to describe all sufficiently late words has to include the whole cycle.

## A shared four-run example

Read bits from low to high. Use $0^a 1^b 0^c 1^d$, starting at $(9,10,9,10)$ and adding independent multiples of four. On both machines the same change passed the 96 sampled inputs for each of these two horizons.

| Elapsed ticks | Change from the input | Example lengths | Total bits |
|---:|---|---|---:|
| 0 | none | (9, 10, 9, 10) | 38 |
| 4 | (−4, +4, −4, +4) | (5, 14, 5, 14) | 38 |
| 8 | (−8, +8, −8, +8) | (1, 18, 1, 18) | 38 |

Two zero runs get shorter while both neighboring one runs get longer. The change preserves width. After four ticks the two zero runs have length five, below the tested minimum of nine. So applying the four-tick record twice would be unjustified at this input. The separate eight-tick observation matters. What happens when the shorter runs disappear is still unknown in general.

**Could it just be two copies?** After the run we compared the sets of minima in the stored records at stride four. For either machine and $t=4,8$, the two-run change $(-t,+t)$ passed for exactly the 16 pairs in $S=\{9,10,11,12\} \times \{2,3,10,11\}$. The four-run change $(-t,+t,-t,+t)$ passed for exactly $S \times S$. We compared the sets themselves. The 256 records at each horizon fit the explanation that the same local change happens twice. This equality on a finite grid does not establish that the scanner resets between pairs.

**Why use ten instead of two?** Some successful input examples cannot be outputs of even one tick. By the [image calculation](../../notes/small-machine-arithmetic.md#exactly-which-outputs-occur), a maximal run of exactly two ones followed by a zero in ordinary high-first notation is forbidden here. Both one runs in the displayed example have length at least ten. Passing that test says only that the word has a predecessor.

**An alternative for review.** On 13815, $(1,9,4,1,10)$ with strides $(0,4,4,0,4)$ gave change $(0,-4,0,0,+4)$ in four ticks. All 34 tested inputs have a varying middle run of ones whose length stays unchanged between the two changing lengths. This example deserves comparison with the simple two-run explanation before building anything. The examples and product check were selected after inspecting the results.

## Results

Each count is a domain and an elapsed time. Overlapping domains and different times can describe the same underlying behavior. **Outside** and **additional** partition the records that passed both grids. The last three columns break out records with three, four or five independent input lengths, all included in **additional**.

| Scanner | First grid | Both grids | Outside | Additional | 3 free | 4 free | 5 free |
|---|---:|---:|---:|---:|---:|---:|---:|
| 13820 control | 66,004 | 66,004 | 1,106 | 64,898 | 22,352 | 27,456 | 6,144 |
| 1494 | 1,012 | 1,012 | 0 | 1,012 | 0 | 0 | 0 |
| 13814 | 870 | 842 | 350 | 492 | 0 | 0 | 0 |
| 13815 | 24,663 | 24,177 | 108 | 24,069 | 6,202 | 12,704 | 2,496 |
| 14031 | 747 | 747 | 0 | 747 | 0 | 0 | 0 |
| 14247 | 1,510 | 1,269 | 0 | 1,269 | 0 | 0 | 0 |
| 40338 | 1,063 | 1,036 | 746 | 290 | 0 | 0 | 0 |
| 40374 | 31,180 | 31,018 | 120 | 30,898 | 4,349 | 10,962 | 13,392 |

Of 61,045 initial hits on the open machines, 944 failed the additional lengths. Requiring both at least three free positions and a change to a free interior position leaves 18,858 records for 13815 and 24,231 for 40374. The outside-only column already picks up these two machines with the present choice of strides and lengths. The gain in expressiveness is being able to describe several moving runs at once.

[Compact counts and raw file hashes](../examples/m15/summary.json) · [Twelve replayable examples](../examples/m15/examples.jsonl)

## What was measured

The question here is whether letting a scanner change more run lengths produces a promising rule on any of the seven fast representatives. We compare two levels on the same finite samples. The earlier [direct screen](../../claude/review/checks/run_laws.py) used a different set of lengths, so its raw counts are not a baseline for this comparison.

A **run** is a maximal block of equal bits. Record lengths low bit first. The last run always consists of ones. A proposed **translation** says that after a fixed number of ticks the runs appear in the same order, with a fixed integer added to each length. All resulting lengths must stay positive. At least one must change. Intermediate words can take any form.

1. **Outside runs only.** Two to four runs. Only the outside lengths vary. Interior lengths are fixed at one or two and must stay unchanged.
2. **More general translations.** Two to five runs. Any two or more lengths can vary independently. Other input lengths are one or two. A fixed input length may also change on output. Report the additional cases separately from the first level.

Two different questions matter. How many lengths can vary independently on input? Does a length on the inside change? These are independent even in the [known equations for 13820](../../lean/SmallMachine13820Runs.lean#L58-L72).

## Controls

Let $W(a,c)=1^a 0 1^c$ and $D(a,b,c)=1^a 0 1^b 0 1^c$. The program must recover the following restrictions of known Lean results before continuing to the seven open machines. The two displayed zero separators in $D$ each have length one.

| Input domain | Expected output | Ticks | Purpose |
|---|---|---:|---|
| $W(a,c)$, odd $a$ from 7, odd $c$ from 1 | $W(a-6,c+6)$ | 6 | [Earlier control](../../lean/SmallMachine13820Six.lean#L14-L20) |
| $D(a,b,c)$, odd $a$ from 3, odd $b,c$ from 1 | $D(a-1,b,c+1)$ | 1 | Three independent lengths |
| $D(a,b,1)$, even $a$ from 2, odd $b$ from 1 | $D(a-1,b+2,1)$ | 1 | Moving middle, fixed end |

**Separate merger diagnostic.** In the last row, release the final length. For odd positive $c$ the known output is $D(a-1,b+1+c,1)$. For even positive $c$ it is $W(a-1,b+1+c)$. The [tests](../tests/test_translations.py) check these two Lean identities at 16 small inputs. This demonstrates a limitation of constant changes. It does not search for mergers on the seven open machines.

## Sampling and accounting

- Try ticks 1 through 8 independently. Preserve longer observations even when their changes are proportional to shorter ones. The shorter rule may cease to apply in between.
- For each stride $m$ in 2, 3, 4, choose each variable minimum independently from 1 through $m$ or 9 through $8+m$. At stride 2 also allow 3, 4, 7 and 8. Every variable uses the common stride and an independent nonnegative index. This does not cover arbitrary periods, thresholds or linked conditions on the lengths.
- There are **256,644 domains per machine**. At width $w$ runs and $n$ allowable minima per variable, the count is $(n+2)^w-2^w-wn2^{w-1}$ after removing the cases with fewer than two variables. Sum over $w=2,3,4,5$ and $n=8,6,8$ for the three strides. Eight horizons give **2,053,152 domain and time pairs** per machine.
- At the minimum input, the number of output runs must match. Their lengths determine the only possible translation. Reject unchanged results. For $d$ variables, check all $2^d$ combinations of indices 0 and 1. Then check the $3^d-1$ additional combinations of 0, 7 and 16 excluding the shared origin. This includes mixed short and long runs. Fresh points are relative to a single candidate. Different domains can overlap.
- Count each domain and tick separately. For display, group by the positions of free lengths, the fixed input lengths, elapsed ticks and the change vector. This grouping omits minima and strides. It is not a count of independent mathematical results. Zero survivors on this grid cannot exclude other formats or domains.

## Reproduce

From `orbit-evolution-lab/`, use Python 3.10 or newer and a fresh output directory. No solver or network service is needed.

```sh
python3 -B replay_translations.py examples/m15/examples.jsonl
python3 -B -m unittest discover -s tests -p test_translations.py

python3 -B screen_translations.py --out runs/translation-01
python3 -B replay_translations.py runs/translation-01/*.jsonl
python3 -B summarize_translations.py runs/translation-01 --out runs/translation-summary
diff -r examples/m15 runs/translation-summary
```

The [screen](../screen_translations.py) uses [OEL’s scanner](../oel/scanner.py). The [replay](../replay_translations.py) separately packs words and uses [Claude’s scanner](../../claude/machines/show.py). It checks the contents of each surviving record. Reproducing coverage requires rerunning the screen. Each JSON line preserves the scanner, minima, strides (zero marks a fixed length), elapsed ticks and signed changes. The local summary records the file digests, counts, example failures and grouped changes.

The [summary program](../summarize_translations.py) reads the completed run and checks its digests. It selects the illustrated cases and compares the sets of starts without running any more orbits. The 12 saved examples take 524 comparisons. The independent replay passed all 7,103,934 comparisons on the seven open machines and 5,199,824 on the control. A comparison is a predicted endpoint against a simulation. Inputs can recur across records.

For a quick view in Wolfram, set the working directory to `orbit-evolution-lab` and evaluate

```wl
With[{rows = Import["examples/m15/summary.json", "RawJSON"]["results"]},
  Dataset[KeyTake[#, {"code", "outside", "additional", "free3", "free4", "free5"}] & /@ rows]]
```
