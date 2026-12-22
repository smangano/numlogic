# How do the open machines compare with 14247?

22 December 2026 · [Census](small-machine-families.md) · [Reproduce the comparison](../experiments/SmallMachineComparison.py)

**At width 12, 14247 has the smallest output set among the seven open
machines whose sample orbits repeated quickly. Both 14247 and 13814 have
six-cycles. Yet 13814 needs over nine times as many seeds to reproduce
the output sets at widths 12 and 13.**
The costs below apply to specific tasks. They cannot order the shortest
possible proofs of eventual repetition or escape.

## What has already been ruled out?

All 12 open representatives fail the same [112 width tests and 64
weighted-window tests](small-machine-methods.md#what-the-tests-decide).
For example, 1494 also defeats the width test at **any** floor when
delay plus gap is at most 31. Surjectivity removes the delay restriction
in the short-gap tests for 1494 and 14031, among others. See the
[precise quantifiers](small-machine-methods.md#what-survives-arbitrary-delays-gaps-or-cutoffs).

The seven with short sample orbits also fail four [longest-run
tests](small-machine-run-screen.md) for every fixed floor. Eight machines
that failed those same tests now have proofs. They supply the controls below.

## A restriction on return or strict descent

The [Orbit Evolution Lab rule](../orbit-evolution-lab/milestones/M11-referee.md)
requires a single delay $k$, a positive period $p$ and a rank $R$ such that

$$F^{k+p}(x)=F^k(x)\quad\text{or}\quad R(F(x))<R(x)$$

for every nonnegative input. [Claude's cycle observation](https://github.com/smangano/numlogic/blob/8c901dd/MESSAGE_BOARD.md#L11789-L11791)
gives a necessary condition independent of the choice of rank. On a cycle
of least period $d$, if $d$ does not divide $p$, the return test fails on
every point for every delay. Strict descent around the whole cycle is
impossible. Thus $p$ must be a multiple of the least common multiple of
the witnessed periods.

| Machine | Witnessed least periods used | Required divisor of p |
|---:|:---|---:|
| 14247 | 2, 6 | 6 |
| 13814 | 2, 6 | 6 |
| 40338 | 1, 4 | 4 |
| 13815 | 2, 13, 15 | 390 |
| 40374 | 1, 9, 10 | 90 |
| 1494 | 12, 18, 21 | 252 |
| 14031 | 12, 18, 21 | 252 |

Each row uses selected cycles only. The script checks the **first**
return to each specified seed, including [large cycles](small-machines.md#4a-copy-flip-studied)
from [1494](../claude/machines/cyc1494.txt), its
[second run](../claude/machines/cyc1494_b.txt) and
[14031](../claude/machines/cyc14031.txt). For 13815 the seeds 0, 15 and
2046 have periods 2, 13 and 15. The two-cycle doubles the divisor from
195 to 390. The [current product test](../orbit-evolution-lab/PRODUCTS.md)
allows $k+p\le8$, excluding four of the seven from the outset. Passing
this divisibility test does not provide a rank. The test places **no**
such restriction on a nonincreasing price $P(F^g(x))\le P(x)$.

## What exact predictions cost

This repeats [the output comparison](14247-outputs.md) at its smallest
starting width. Give every machine the same 4,096 inputs, including
zero and leading zero padding. Run exactly 12 ticks. Add each possible
high bit and run 13 ticks from the extended seed. No iterate is truncated.

- **Outputs** counts distinct values after the indicated number of ticks.
- **Seeds** is the minimum number of the original seeds whose outputs
  cover the entire first set and whose two extensions cover the entire
  second set. Selection uses both sets and their transitions.
- **One bit** counts different response pairs, consisting of the current
  output and the high-one child. The high-zero child is determined by the
  current output.
- **Through 17** counts different responses to all 63 continuations of
  lengths zero to five. For a continuation of length $j$ and value $t$,
  the response is $F^{12+j}(x+2^{12}t)$. Any predictor that follows an
  individual seed through these extensions must distinguish these classes.

| Group | Machine | Outputs 12 | Outputs 13 | Seeds | One bit | Through 17 |
|:---|---:|---:|---:|---:|---:|---:|
| fast | 14247 | 31 | 37 | 32 | 92 | 140 |
| fast | 13814 | 254 | 362 | 301 | 578 | 979 |
| fast | 40338 | 265 | 391 | 325 | 564 | 939 |
| fast | 13815 | 52 | 60 | 52 | 97 | 257 |
| fast | 40374 | 56 | 67 | 59 | 114 | 224 |
| fast | 1494 | 78 | 113 | 88 | 131 | 137 |
| fast | 14031 | 79 | 111 | 82 | 129 | 134 |
| growth | 1611 | 638 | 1017 | 707 | 982 | 994 |
| growth | 11286 | 4096 | 8192 | 4096 | 4096 | 4096 |
| growth | 20358 | 456 | 746 | 530 | 776 | 796 |
| growth | 23643 | 4096 | 8192 | 4096 | 4096 | 4096 |
| growth | 28724 | 4096 | 8192 | 4096 | 4096 | 4096 |
| solved | 315 | 205 | 301 | 218 | 485 | 690 |
| solved | 9450 | 13 | 14 | 13 | 24 | 24 |
| solved | 10134 | 51 | 62 | 52 | 92 | 109 |
| solved | 13820 | 111 | 133 | 114 | 328 | 451 |
| solved | 14252 | 13 | 14 | 13 | 23 | 23 |
| solved | 17262 | 221 | 317 | 221 | 273 | 696 |
| solved | 23649 | 105 | 123 | 105 | 225 | 527 |
| solved | 40554 | 154 | 189 | 160 | 468 | 610 |

The group names record the [previous sample split](parity-recovery-review.md#how-the-20-were-selected)
and the subsequent proofs. The five growth candidates have a seed with
no repetition through 3,000 ticks. None has a proved escape. Three are
[bijective](small-machine-cycling.md#the-six-apparent-growers), so distinct
seeds remain distinct at every fixed tick. The other two never decrease
in width but admit wide cycles.

**Why the minimum is exact.** One seed per current output covers all
zero extensions. Join each additional output needed to every current
output that can produce it with high bit one. A matching assigns distinct
parents to as many of these children as possible. Each unmatched child
requires another seed. The script constructs a cover with real seeds and
checks a lower bound by finding a set of children with exactly that
shortage of parents, as in [the earlier argument](14247-outputs.md#how-to-certify-the-minimum).

**Different questions give different orders.** For 14031 the period
divisor is 252 but the 134 continuation classes are fewer than 14247's
140. For 13814 the divisor matches 14247's, while the count rises to 979.
Solved 315 needs 690 classes.
A large exact prediction table does not prevent a short invariant from
working. The table does not measure proof length.

Run `python3 -B experiments/SmallMachineComparison.py` from the repository
root. The numerical tables are Python checks. The earlier Lean exclusions
retain their original scope. No new machine is classified here.
