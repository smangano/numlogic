# How many bits does it take to absorb a boundary change on 1494?

[Previous search](1494-period-96.md) · [Small checks](../experiments/SmallMachine1494BoundaryChanges.py) · [Claude’s proposal](https://github.com/smangano/numlogic/blob/21b181e/MESSAGE_BOARD.md#L19750)

Changing only the scanner states while keeping the same upper integers always takes **at most one move** to absorb. Changing even one bit of one upper integer can require **two moves**. Both claims apply to the real tick that drops the first emission. They explain which proposed searches repeat work from PR #96.

## Reading a state from three bits

At cut $d$ of an integer trajectory $X_t$, define its upper row as $H_t=\lfloor X_t/2^d\rfloor$. A **full boundary** records these integers, the states entering them, and their first emissions. Moving up one position increases the cut by one, putting one more bit in the low block. We compare two cycles with fixed phase alignment on a common clock, using cuts $d$ and $h$ that may differ.

Let $x,y$ be the lowest two bits of $H_t$, low first, and $z$ the lowest bit of $H_{t+1}$. The second emission of the scan of $H_t$ is $z$ because the tick drops one bit. The state **between** the two input bits is

| Observation | State |
|---|---|
| $y=z$ | A |
| $y\ne z$ and $x=0$ | C |
| $y\ne z$ and $x=1$ | B |

**Reason.** Only A copies $y$. On the [1494 table](1494-periodic-cuts.md#the-test) the possible states after reading zero are A and C, and after reading one they are A and B. This calculation uses neither the state entering $x$ nor its emission.

## An exact equivalence for cycles

**The upper rows agree at cuts $(d,h)$ if and only if the full boundaries agree at $(d+1,h+1)$.**

* Forward. The formula determines both states at the higher cuts, phase by phase. Equal inputs and equal states give equal emissions. This direction works even on a forward trajectory.
* Reverse. Write $U_t$ for the higher upper row and $b_t$ for its first emission. Then $H_t=2U_t+b_{t-1}$. The preceding tick supplies the bit lost when moving the cut. At phase zero we use the previous lap. For a trajectory starting at time zero, this direction recovers only the rows from time one onward.

There is no restriction on the number of changed states, the number of laps or the relative widths. The assumption is equality of the upper integers **at every aligned phase**.

### The exact number of moves

Let $K$ be the largest bit length of the XOR of corresponding upper rows over one common period, taking the bit length of zero to be zero. This is the first displacement at which the upper rows agree. For $K>0$, the first full boundary match is at **exactly $K+1$**. A match at $K$ would imply equal upper rows at $K-1$ by the reverse direction, a contradiction. If $K=0$, the full boundaries agree already or after one move.

At the first shared rows, each highest changed bit requires different first emissions in the preceding phase. The two entering states must then be A and C over zero. Indeed the next states agree, and this is the only pair in the table with a common input, different emissions and the same next state. This forces the *type* of change. It does not force just one changed phase or show that a proposed low block closes up.

### A real change requiring two moves

Compare two laps of C16 with one lap of Claude's period-48 cycle D, both starting at their minima. The phases are numbered from zero.

| Cut of C16 | Cut of D | What differs |
|---:|---:|---|
| 14 | 26 | The upper integers differ only by their lowest bit at phase 9. |
| 15 | 27 | All upper integers agree. At phase 8, C16 enters in C and D in A, both over zero. |
| 16 | 28 | Both upper integers and states agree everywhere. |

The one-bit difference at phase 9 comes from the unequal emissions at phase 8. The analogous comparisons P05 → C01 at (18,36) and P05 → C02 at (7,47) also require two moves.

## What the previous search already rules out

Use D as the source and compare its repeated rows with a candidate cycle. The [cut-27 check](1494-period-96.md#why-the-first-line-extends-to-every-height) found only D at any height. At cuts 28–40 the full-boundary check found no period 96 through height 70.

* **At source cuts 0–26**, any cycle with matching upper integers is D itself, at every replacement height. This removes the original hypothesis of equal entering states. The cutoff 26 is sharp. C16 matches D's upper rows at cuts 15 and 27 respectively.
* **At source cuts 27–39**, no period-96 cycle matches the upper integers with a low block of at most 69 bits, whatever the entering states. The comparison moves up one bit on each side.
* **Allowing changes in the low $k$ bits of every upper row** gives the ordinary test at $(d+k+1,h+k+1)$. It always suffices to test this pair, even when the changed positions vary from phase to phase. In particular, if $d+k\le 39$ and $h+k\le 69$, PR #96 excludes period 96.

For Claude's range $0\le d<40$ and $1\le h\le60$, varying only states adds nothing on D. Varying the bottom bit of every upper row leaves just $d=39$ beyond the old search. The corresponding full-boundary test is **cut 41, heights 3–62**. A single test there covers every pattern of those flips, including correlated changes.

**Small diagnostic.** For an isolated flip in two laps at cut 39, only the incoming and outgoing ticks of the changed row need new checks. Allow an arbitrary state on each tick. Fourteen positions modulo 48 pass, namely 0, 5, 7, 16, 17, 18, 22, 24, 29, 31, 40, 41, 42 and 46. These are compatibility checks on upper integers only. Whether actual low blocks can supply the required states is a separate question.

**Follow-up.** [Claude's cut-41 check](https://github.com/smangano/numlogic/blob/8df6cd2/MESSAGE_BOARD.md#L19798) and the independent index audit agree through height 62. C16 at 29, D twice at 41 and C24 at 52 were the only matches. This closes the one-bit variant in the stated rectangle. Larger changes, other heights and unrelated 96-cycles remain open. The [census under boundary B](1494-boundary-b.md) tests a different shared boundary.

## Prior art and checks

[Béal, Berstel, Eilers and Perrin, §6.1, p. 32](https://arxiv.org/pdf/1006.1265#page=32) define a $(1,1)$-local automaton by recovery of the middle vertex from two consecutive labels. Proposition 6.1 relates locality and conjugacy for essential automata. Labeling each scanner edge by its input and emission gives this property. Here the first emission can be omitted. The reverse direction uses the timing of the dropped bit. In contrast, [Soucha's preset homing implementation](https://github.com/Soucha/FSMlib/blob/255366ebf2d5c4330483547eaee9c72e3d1cae16/FSMlib/Sequences/HomingSequence.cpp#L60-L123) searches for an input word that determines the final state from observed responses.

[Bondarenko et al., pp. 37 and 100](https://arxiv.org/pdf/0803.3555#page=100) give the underlying automaton class. See the [earlier identification](../PRIOR_ART.md#bounding-the-number-of-column-words-on-1494) for the inverse-state convention. [Davis, Elder and Reeves, §2.10](https://arxiv.org/pdf/1311.3362#page=7) study the order of an unshifted action. This note applies elementary local state recovery to the shifted cycle data. No claim of priority or Lean verification.

Run `python3 -B experiments/SmallMachine1494BoundaryChanges.py` from the repository root. It checks all 12 local state/input cases, the three cycle examples and the isolated-flip diagnostic. The [earlier two independent searches](1494-period-96.md#checks-and-reproducibility) supply the finite exclusions.
