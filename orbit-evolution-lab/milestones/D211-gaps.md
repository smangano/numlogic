# D2.11 · Why 14031 needs at least 401 states for either task

A reader scans the ordinary binary expansion of a positive integer from the least significant bit up. It updates its state after each bit and gives an answer at the end. **For either task below, the reader passes through 401 distinct states in every 401 consecutive positions of its zero transition**, starting from its initial state. The positions can be arbitrarily far out.

| Task on scanner 14031 | Required behavior | [D2.9](D29-routes.md) | [D2.11](../examples/d2/D211Meaning.lean) |
|---|---|---:|---:|
| Route | Distinguish inputs whose first zero follows 1 from inputs whose first zero follows 2 | ≥ 84 | **≥ 401** |
| Positive clock | Advance the label by one modulo a fixed $g\ge2$ on each tick from a positive input | ≥ 99 | **≥ 401**, and $g=3$ |

The three states of 14031 implement **one tick**. The 401 count concerns a different machine that reads the starting number once to answer a question about its future. For the route task the reader can say anything on orbits that never reach zero. The clock must advance on all positive inputs, including the last tick into zero. Its rule makes no demand on the tick out of zero.

[Explore the proof in Wolfram](../wolfram/D211Gaps.nb) · [400 witness rows](../examples/d2/d211-gaps.csv) · [Lean statements](../examples/d2/D211Meaning.lean) · [Lift](../lean/OELRouteLift.lean) · [Counting](../lean/OELRouteGaps.lean)

## Why the two columns need different examples

A common ending is a positive high part $h$ appended to two strings of low zeros. At position zero the resulting inputs are $h$ and $2^d h$, where $d$ is the difference in lengths. Write $t$ for the first tick at zero and $e$ for the preceding value. The clock labels along the three-cycle $23\to57\to116\to23$ force $g$ to divide 3 by the [D2.8 proof](../examples/d2/D28Clocks.lean#L172-L182). The starting phase is therefore the label at zero minus $t$ modulo three.

| Gap | Task | $h$ | Two entrances $e$ | First hits $t$ | What separates them |
|---:|---|---:|---|---|---|
| 1 | Route | 1 | 1, 2 | 1, 1 | Different entrances despite equal times |
| 1 | Clock | 5 | 2, 1 | 3, 7 | Times congruent to 0 and 1 modulo three |
| 400 | Route | 1 | 1, 2 | 1, 2,470 | Different entrances despite equal residues |
| 400 | Clock | 5 | 2, 2 | 3, 2,558 | Times congruent to 0 and 2 despite equal entrances |

[Claude’s review of #150](https://github.com/smangano/numlogic/commit/3bb6b4d3) supplied the [single-orbit search](../../claude/review/checks/oel-d210/gaps.py) and the route bound. Using only the route evidence at gaps divisible by three gives a clock bound of 134. We compared the first hitting times directly in the same sample of odd $h$ below 128 and gaps 1 through 400. This covers every gap for the clock too. The saved endings differ between the two tasks in 144 rows. Each row supplies sufficient examples. Minimal endings are unnecessary.

## How 400 checks per task cover arbitrary positions

Let $F$ be one tick of 14031. Let $A$ be its raw scan from state 2, equivalent to starting the unshifted scanner of 1494 in its initial state. The [lift proof](../lean/OELRouteLift.lean) uses the [finite decoder](../../lean/SmallMachineParents.lean) and the identities

$$F(4x)=1+2A(x),\qquad F(1+2x)=A(x),\qquad A(2x)=2A(x).$$

Given a first hit from $x>0$, start instead from $4A^{-2}(x)$. The first two ticks visit $1+2A^{-1}(x)$ and then $x$. Both new values before reaching $x$ are positive. Thus the first hit is delayed by exactly two ticks and the entrance is preserved. Because the inverse commutes with doubling, we can do this to both inputs in a pair and keep the same gap.

For prefix lengths $k$ and $k+d$, put $m=k+(k\bmod 2)$. Append the same ending

$$H=2^{m-k}A^{-m}(h)$$

to both. The two inputs $2^kH$ and $2^{k+d}H$ acquire exactly $m$ extra ticks. The factor of two for odd $k$ supplies the remaining zero in the ending. Every difference in entrance or in first hitting time modulo three survives.

In the notebook compare **6 and 12** on **Route**. Six inverse scans send 9 to 85. The new inputs 5,440 and 348,160 reach 9 and 576 together after six ticks, then enter zero via 1 and 2. Compare **5 and 11**. The ending doubles to 170 and the same two inputs work.

Two prefixes that leave the reader in the same state would give identical answers on every common ending. This is the [standard distinguishability argument, Lemma 2.2](https://www.cs.columbia.edu/~tal/3261/fall24/Handouts/3_Myhill_Nerode.pdf#page=1). Any two distinct lengths in a window of 401 positions have a gap between 1 and 400. The lift therefore separates every pair in the window. See [D2.10](D210-continuations.md) for the earlier argument and its relation to eventual periodicity.

**The remaining gap.** The first and last states of a window of 402 could still coincide under these tests. There is no proof that a 401-state reader exists, that all finite readers fail, or that 14031 eventually cycles on every input. The lift varies the starting position while preserving the distance. The zero-prefix approach to unbounded memory still needs a witnessed positive multiple of every candidate period.

## What Lean checks

- Four first-hit modules cover [the small inputs and gaps 1–100](../examples/d2/D211Hits100.lean), [101–200](../examples/d2/D211Hits200.lean), [201–300](../examples/d2/D211Hits300.lean) and [301–400](../examples/d2/D211Hits400.lean). This keeps compilation within the original worker’s per-module time limit. There are 560 distinct inputs and 696,443 ticks, reusing shared paths across 800 pairs. Each first hit includes positivity at every earlier tick. The longest takes 3,044 ticks.
- A [trace generator](../lean/OELRouteData.lean) supplies only a natural number encoding a proposed sequence of inputs. The [packed checker](../lean/OELRoutePacked.lean) uses 432 bits per input, including three guard bits. It checks a whole segment by bit operations. Lean proves that acceptance implies the actual scanner steps and excludes earlier zeros. Those field sizes apply only to the finite examples. No size restriction occurs in the lift.
- [D211Gaps.verified](../examples/d2/D211Gaps.lean) establishes coverage for every gap from 1 through 400. [D211Meaning](../examples/d2/D211Meaning.lean) gives the window theorem, both reader bounds and the corollary for an invariant above 2 that distinguishes 1 and 2.
- The [replay driver](../oel/d211lean.py) compiles the project modules in a fresh directory, replays them with `leanchecker` and audits the theorem dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The standard library and the pinned Lean toolchain are assumed. There is no `native_decide` or assumption that Python or Wolfram evaluated the orbits correctly.

From `orbit-evolution-lab` run

```sh
python3 -B -S d2.py gaps --check examples/d2/d211-gaps.csv
python3 -B -S d2.py gaps --check examples/d2/d211-gaps.csv --replay
python3 -B -S -m unittest discover -s tests -p 'test_d211.py' -v
WolframKernel -noinit -noprompt -script wolfram/D211GapsTest.wls --full
```

The first command independently checks the CSV in Python. The second also checks Lean. Use `--lean DIR` in place of `--replay` to write the four first-hit modules and the combined proof to a new directory after checking them. CI compares the five files byte for byte with the saved proofs. The Wolfram test follows all 800 pairs separately, counting repeated paths for 1,023,461 ticks. The notebook can display $k$ from 0 through 400 with gaps up to 400. The theorem holds for every natural $k$.
