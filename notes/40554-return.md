# Why every orbit of 40554 repeats

[Lean proof](../lean/SmallMachine40554Cycles.lean) · [Hand argument and review](https://github.com/smangano/numlogic/blob/1ed1f91/MESSAGE_BOARD.md#L12231-L12360) · [Verification](#verification)

Two machines can share all six transition rules and need different proofs.
The [proof for 13820](run-readings.md) ends at a block of $6k$ ones.
For **40554** the number of ones can increase even on two successive
returns to the same type of word. Counting the ones together with a
correction of 0, 2 or 4 gives an exact invariant at these visits.

## What carries over

Write $G$ for one tick of 13820 and $F$ for one tick of 40554.
Both read binary words from the low end, continue on zeros after
the last one and discard the first output bit. In the
[13820 table](run-readings.md#13820-first-loses-nearly-all-its-zeros),
40554 starts in C instead of A. The state names 0, 1, 2 in 40554
correspond to C, A, B in 13820.

Feed 13820 an extra low one. This moves the scanner to C, and the
tick discards that one's output. C copies the first bit it reads.
The remaining output after that bit is exactly $F(x)$. Thus

$$G(2x+1)=2F(x)+(x\bmod 2).$$

On odd inputs the added low one survives. On even inputs it disappears.
That is where direct simulation by the same encoding stops. Dividing
by two and taking the integer part still gives a way to reuse every
[one-step equation](../lean/SmallMachine40554.lean).

The earlier proof about the part above the original input works
for **all** incoming states. At each tick the cut marking that part
moves down one position. By tick $n$ an $n$-bit input must have one of
the following forms in low-first order.

| Form | Word | Restriction |
|---|---|---|
| $M(n)$ | $1^n$ | Includes zero at $n=0$ |
| $W(a,c)$ | $1^a 0 1^c$ | |
| $D(a,b,c)$ | $1^a 0 1^b 0 1^c$ | $b$ odd |

The definitions allow $c=0$. A high zero beyond the top one contributes
nothing to the integer.

## Reaching the words we will count

We watch for $W(a,c)$ with **even** $a$ and **odd** $c$.
The [entry proof](../lean/SmallMachine40554Entry.lean) covers every case.

* Zero is fixed. For positive $n$, an even $n$ takes $M(n)$ to $M(n-1)$,
  and an odd $n$ takes it to $W(n-1,1)$.
* A word of type $D$ either becomes a $W$ or reduces its first run by
  one while keeping the middle run odd. At $a=0$ it becomes $W(b,c+1)$.
* For $W$ with odd $a$, the next pair is $(a-1,c+1)$. Now $a$ is even.
  If $c$ is even too, $a=0$ leads to $M(c)$, while $a\ge2$ gives
  $(a-1,c)$ then $(a-2,c+1)$.

For example, $W(1,1)$ takes four ticks to qualify. The integer path
is $5\to6\to3\to1\to2$, ending at $W(0,1)$.

## Returns take at most seven ticks

From a qualifying pair the [checked transitions](../lean/SmallMachine40554Return.lean)
give the following choices. Each row specifies a visit. We do not need
to prove that it is the first possible visit.

| Condition | Pair reached | Ticks | Change in $L=a+c$ |
|---|---|---:|---:|
| $a\ge6$ | $(a-6,c+6)$ | 6 | 0 |
| $a=0,\ c=1$ | $(0,1)$ | 5 | 0 |
| $a=0,\ c\ge3$ | $(c-3,3)$ | 4 | 0 |
| $a=2$ | $(c+1,3)$ | 4 | +2 |
| $a=4$ | $(c+3,1)$ | 7 | 0 |

Read the correction $h$ at row $L\bmod 6$ and column $a\bmod 6$.

| $L\bmod 6$ | 0 | 2 | 4 |
|---|---:|---:|---:|
| 1 | 0 | 1 | 0 |
| 3 | 0 | 2 | 2 |
| 5 | 1 | 1 | 0 |

When $L$ increases by two, $h$ falls by one. All other rows of the
return rule preserve both numbers. Consequently $P=L+2h$ stays constant
at the selected visits. For instance, the orbit starting at 11 gives

| Tick | Integer | $(a,c)$ | $L$ | $h$ | $P$ |
|---:|---:|---|---:|---:|---:|
| 0 | 11 | (2,1) | 3 | 2 | 7 |
| 4 | 59 | (2,3) | 5 | 1 | 7 |
| 8 | 239 | (4,3) | 7 | 0 | 7 |
| 15 | 191 | (6,1) | 7 | 0 | 7 |
| 21 | 254 | (0,7) | 7 | 0 | 7 |
| 25 | 239 | (4,3) | 7 | 0 | 7 |

Every selected word has at most $P+1$ bits, including its zero.
Starting at such a word, every interval of seven consecutive ticks
contains a selected visit. Infinitely many visits to a finite set force
a repeated integer. Determinism then forces a cycle. The
[theorem](../lean/SmallMachine40554Cycles.lean) covers every starting
integer and makes no assertion about the least periods of the cycles.

## Verification

Run the following from the repository root with Lean 4.29.0.

~~~sh
python3 -B experiments/SmallMachine40554Audit.py
~~~

The script builds in a fresh directory, replays the new proofs, checks
their axioms and compares 1,024 inputs with a separate Python decoder.
The [census](../lean/SmallMachineReturnCensus.lean) also incorporates
[Claude's two-tick price for 315](315-independent.md) and the projection
from 28706.
