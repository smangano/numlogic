# A limit on extending the path to the four-tick loop

15 December 2026

At every switch position $k=5+10j$, the [four-tick loop](switch-zero.md#a-four-tick-loop-at-infinitely-many-widths)
at $A=(3Q-19)/11$, $Q=2^k$, has weight $+1$. It is a loop of the
low bits. To use it to build integer cycles, it suffices to get from 0
to $A$ and back. We can do this at four widths. Whether this works
at infinitely many widths remains open.

## What a ten-bit extension must change

Write $k=2r+1$, so $r=2+5j$ and $Q=2\cdot4^r$. The first $r$ pairs
from 0 read only even inputs. Suppose the whole route to $A$ takes
$r+t$ pairs and reads $u$ odd inputs. Then

$$
u\le 2t,\qquad r\le t+2+4\cdot3^{\max(u-1,0)}.
$$

In particular, with at most $T$ pairs after the first $r$ we must have

$$5j\le T+4\cdot3^{\max(2T-1,0)}.$$

Thus **adding five pairs each time we extend the machine by ten bits
eventually fails**, even if we rewrite every control. The extra number
of pairs beyond $r$ must grow at least logarithmically. The estimate is
a necessary condition and can be quite weak at small widths.

[Lean proofs](../SmallMachineApproach.lean) are named
`approach_bound` and `no_bounded_tail`. The auxiliary
[walk definition](../SmallMachineTail.lean) records both counts and
is equivalent to the previous low graph with weight $u-(r+t)$.

### Why the number 11 matters

Each initially all-even pair sends $L$ to $(L+aQ)/4$, with a freely
chosen control bit $a$. After $r$ pairs we have $L=2X$, where $X$
has $r$ base-four digits, all 0 or 1. Indeed, after $i$ pairs the
value is $2\cdot4^{r-i}\sum_{h<i}a_h4^h$. Every suffix satisfies
$3(X\bmod 4^s)<4^s$ for $0\le s\le r$.

The ordinary affine branches give, after the remaining $t$ pairs,

$$4^t A\equiv 3^u(2X)+B\pmod Q,\qquad
0\le3B\le3^u(4^t-1).$$

The controls disappear modulo $Q$ after clearing the divisions.
Each odd tick at position $i$ contributes $2^i$ times a power of
three at most $3^u/3$ to $B$. Multiply the congruence by 11 and
substitute $11A=3Q-19$. The number $H=(19\cdot4^t+11B)/2$ is an
integer, is nonzero modulo 11, and satisfies $H\le12\cdot3^u4^t$.
With $D=11\cdot3^u$ we obtain $4^r\mid DX+H$.

For $t+3\le s\le r$, the integers

$$C_s=\frac{D(X\bmod4^s)+H}{4^s}$$

lie in $[0,4\cdot3^u)$, since $11/3+12/64<4$. They satisfy
$4^s C_s\equiv H\pmod D$.

Choose five lengths $s=t+3+i\cdot3^{\max(u-1,0)}$ for $i=0,\ldots,4$.
If all five fit, their $C_s$ are

* **equal modulo $3^u$**, since $4^{3^v}\equiv1\pmod{3^{v+1}}$ by
  repeated cubing, and
* **all different modulo 11**, since 4 has order five modulo 11,
  the stride is coprime to five and $11\nmid H$.

Only four integers in the interval can share one residue modulo
$3^u$. The fifth length cannot fit, giving the bound.
[Lean checks the modular argument](../SmallMachineFiveSamples.lean).

## Finding actual paths

[Search code](../claude-machines/switch_approach.py) grows two sets of
paths, starting from opposite ends. For the backward step from $y$,
the intermediate value $M$ can be $2y$, $(2y-1)/3$ or
$(2y+2Q-1)/3$ when integral and in range. For each such $M$ there
is one candidate predecessor of each parity, given by $2M$ or
$(2M-1)/3$ modulo $Q$. Division by three here uses its modular inverse.
For an odd predecessor $x$, discard the case $2M-3x-1=-2Q$,
which violates the carry guard. The parity of the multiple of $Q$
gives the control bit.

| $k$ | $A$ | Pairs to $A$ | Pairs back | Weights | Laps sufficient for positive return |
|---:|---:|---:|---:|---|---:|
| 5 | 7 | 8 | 4 | −4, +1 | 4 |
| 15 | 8,935 | 14 | 16 | −10, +7 | 4 |
| 25 | 9,151,207 | 27 | 19 | −17, +4 | 14 |
| 35 | 9,370,837,735 | 37 | 37 | −18, +14 | 5 |

[Lean checks both directions at 5 and 15](../SmallMachineZero.lean)
and [at 25 and 35](../SmallMachineApproach.lean). The displayed
lengths are from the executable witnesses. No minimality is required.
The two new pairs of control words in chronological order are

| $k$ | From 0 | Back to 0 |
|---:|---|---|
| 25 | `100000011110101111000111001` | `0110110110100011011` |
| 35 | `1001100111010000010111111100101010010` | `0011100101110110010100011101100111101` |

Run `python3 -B claude-machines/audit_returns.py` for a clean Lean
build and the integer replays. The search script also compares every
forward and backward edge at widths 2 through 11. At each of the four
widths it chooses extra laps to fit two distinct blocks of 256 pairs,
closes the high bits, then verifies the literal integer trajectory has
least period 1,024. The [general proof of exponential growth](switch-zero.md#turning-one-positive-return-into-two-blocks)
in the number of cycles at each fixed width is on paper. These are
modified machines. The construction gives no cycle for ordinary Collatz.
