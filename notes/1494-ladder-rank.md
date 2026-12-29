# Three ladder steps return to the same two prefixes

[Lean proof](../lean/SmallMachine1494Ladder.lean) · [Replay](../experiments/SmallMachine1494Ladder.py) · [Original seed](../claude/review/checks/structure-1494/qwidth-1494.log#L58) · [Review](https://github.com/smangano/numlogic/commit/5ab819a)

**A rank that sees only the first 20 binary digits and the first 39
column states cannot strictly decrease on every finite ladder step of
1494.** This holds for any function of both observations together,
including all shorter prefixes. A single 18-tick stretch of one actual
orbit proves it. The result concerns the proposed proof method.
Whether every orbit eventually repeats remains open.

## Which comparisons count?

Write G for a gain of one bit and S for a loss of two. In
[Claude's ladder](1494-structure.md#73-the-ladder), an escaping orbit
would have a last visit to each sufficiently large width. To compare
consecutive last visits without asking a program to know the future,
use the following finite test. Write $x \triangleright y$ if

1. the first tick from $x$ gains one bit,
2. the orbit then reaches $y$ at that new width, possibly immediately,
   without dropping below it in between, and
3. the next tick from $y$ gains one bit.

The next tick witnesses eligibility and is outside the segment. Every
consecutive pair of last visits on an escaping orbit passes this test.
A segment can pass it even if the orbit later comes back down.

A strict natural-valued rank on all such segments would rule out escape.
Conversely, if every orbit is eventually periodic, its maximum future
width minus its current width gives such a rank. The interesting question
is what information a rank can use without already knowing that maximum.

## A single-orbit obstruction

The [previous study of prices](1494-cycle-search.md#2-what-distinctions-are-mandatory)
used the same 57-bit seed `0x1e6da0363a6e6ec`. We tested it first. The
new question allows the rank to fluctuate inside an excursion. The
following four rows still force three strict comparisons.

| Tick | Width | Row | Moves to the next cut |
|---:|---:|---:|---|
| 33 | 60 | 800228283114174169 | G [GGS GGS GGS] |
| 43 | 61 | 1634549318659628005 | G [GGS] |
| 47 | 62 | 3197798051409363630 | G [GGS] |
| 51 | 63 | 6401831509453869289 | Next tick is G |

Each bracketed block ends where it started in width. Within each GGS,
the changes relative to its start are +1, +2, 0. In particular, each of
the three comparisons qualifies even if empty excursions are disallowed.

For each row separately, start the [column](1494-columns.md#1-columns-cells-and-the-pairing-form)
just above its highest bit. Record the arriving scanner states in time
order, including the final fresh A. After $t$ ticks, that fixed cut lies
above $n-t$ low positions for a row initially $n$ bits wide. The Python
replay follows that moving position. Lean builds the column by passing
the bits through the scanner states. The first and last observations agree
exactly up to these lengths.

~~~text
20 leading bits    10110001101011111011
39 column states   BBAAABACACAAAACBBBBAAAAAAAAAACBBBAAAAAA
~~~

Both columns start with B. Stripping initial A states gives the same
comparison. The 21st bits differ, as do the 40th states. Those figures
describe this witness only. They do not establish a sufficient window.

For a score depending only on the displayed information, the comparison
would require

$$
R(x_{33}) > R(x_{43}) > R(x_{47}) > R(x_{51}) = R(x_{33}).
$$

The **observations** return. The integers at the two ends are distinct.
No repeated traversal of the segment is assumed.

## Scope of the proofs

- `segments` and `agreement` check the finite steps and the exact common
  prefixes. `provenance` replays the first 33 ticks from the logged seed.
- `separates` applies to any irreflexive transitive ordering.
  `no_joint_rank` rules out every natural-valued function of up to 20
  leading bits and up to 39 column states. Either length may be zero.
- `no_monotone_width_rank` also allows the exact width provided the score
  cannot fall as width increases with the two observations fixed.
  Otherwise the endpoint scores need not agree or increase.
- `no_low_rank` rules out any fixed number of low bits **alone**.
  For $n\ge0$ the two ticks
  $2^{n+2}\to 7\cdot 2^{n+1}\to 29\cdot 2^n$ are both gains.
  The first two integers agree on their lowest $n+1$ bits. This separate
  example uses the empty excursion.

The proof does not exclude combining the high and column observations
with additional low bits, arbitrary dependence on width, a restriction
to rows above a larger threshold, or a different test for last visits.

## Decision and replay

[Claude proposed](https://github.com/smangano/numlogic/commit/5ab819a)
measuring the spread in the longest chain over rows with the same
description. That tests prediction of the least rank. The
[revised test](https://github.com/smangano/numlogic/commit/f0fd679)
looks directly for impossible strict comparisons. The target was 16
symbols per observation. The first archived climb we tested gave a cycle
for both together, so we stopped without enumerating all starts below
$2^{24}$. The longer matches above are the lengths at this same pair.

~~~sh
python3 -B experiments/SmallMachine1494Ladder.py
lake build --wfail SmallMachine1494Ladder
lake env leanchecker -v SmallMachine1494TopPrices SmallMachine1494Ladder
~~~

The Lean module uses kernel reduction and reports only `propext` and
`Quot.sound`. The archive and Python search supply no assumptions to
the proof. See the [prior-art comparison](../PRIOR_ART.md#finite-ladder-steps-on-1494).
