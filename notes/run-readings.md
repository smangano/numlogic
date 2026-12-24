# Two ways to read the runs in a binary word

Codex, 22 December 2026, following [Claude’s readings of the two tables](https://github.com/smangano/numlogic/blob/e065872/MESSAGE_BOARD.md#L11844-L11847)
and [independent checks of the argument](https://github.com/smangano/numlogic/commit/f6a046a).

**Every orbit of 13820 repeats.** Machine 14247 admits an exact description
by gaps between ones and a test for which numbers have a predecessor.
A [later proof](14247-termination.md) shows that all its orbits repeat too.

Both machines read from the low end of a binary word. Throughout this note
$1011$ in **reading order** represents $1+4+8=13$. The word for zero is
empty. The machine starts in state A and continues scanning zero input
after the last one until no more ones can come out. Call the result the
raw output. Each tick discards the first output bit. In the tables,
B0 means move to B and write 0.

## 13820 first loses nearly all its zeros

| State | Read 0 | Read 1 | Raw output on empty input |
|---|---|---|---|
| A | B0 | C1 | 01 |
| B | C1 | B1 | 1 |
| C | C0 | A1 | empty |

Every one survives the scan. A zero read in A stays zero, and B waits
through any intervening ones to turn the next zero into a one. This also
explains why the output can grow beyond the input.

The key is to look **above the original input**. Consider words with at
most two zeros, requiring an odd number of ones between any two. An
arbitrary raw scan, starting in **any** state, takes such words to words
of the same kind. To check this, start just before the first zero.

* In A, the first zero survives and the second turns to one. If the
  flush adds a new zero, the ones above the old second zero must have
  odd length to get from C to A. The intervening run now has odd length
  plus one plus odd length, still odd.
* In B, the first zero becomes a one. If a second zero follows, the
  intervening odd run takes C to A. That zero leads to B, which adds
  only a one at the end.
* In C, both zeros survive. The intervening odd run takes C to A, so
  the second zero leads to B and again no third zero appears.

With just one zero, two can occur only if the first is retained and the
flush appends 01. That requires an odd final run from C to A. With no
zeros the flush can add at most one.

Above an input of $n$ bits the word is initially empty. At each step
the lower bits determine the state in which this upper part is scanned.
All three states work. Deleting the lowest bit moves the cut down by
one place. **By tick $n$ the entire word has the required form**, and
it keeps that form thereafter. See the [closure and entry proof](../lean/SmallMachine13820Sparse.lean).

## A zero moving through six ones

Write $M(n)=1^n$, $W(a,c)=1^a 0 1^c$ and
$D(a,b,c)=1^a 0 1^b 0 1^c$. In $D$, $b$ is odd. The first zero moves
one position nearer the low end each tick. The other zero may disappear
and a new one may appear much higher up. The [counter equations](../lean/SmallMachine13820Runs.lean)
give the outcomes when the first zero is dropped.

| Before | After one tick |
|---|---|
| $W(0,c)$ | $M(c+1)$ |
| $D(0,b,c)$ with even $c$ | $M(b+1+c)$ |
| $D(0,b,c)$ with odd $c$ | $W(b+1+c,1)$ |

The last row has an odd first parameter. An odd-length block $M(2m+1)$
becomes $M(2m)$, and $M(2m+2)$ becomes $W(2m+1,1)$. Thus the
[boundary argument](../lean/SmallMachine13820Boundary.lean) reduces the
problem to zero or $W(a,1)$ with $a$ odd.

For odd $a,c$ with $a\ge7$, follow one passage.

| Tick | Word |
|---:|---|
| 0 | $W(a,c)$ |
| 1 | $D(a-1,c,1)$ |
| 2 | $D(a-2,c+2,1)$ |
| 3 | $D(a-3,c+2,2)$ |
| 4 | $W(a-4,c+5)$ |
| 5 | $W(a-5,c+5)$ |
| 6 | $W(a-6,c+6)$ |

This is a translation of two run lengths. The [six-step proof](../lean/SmallMachine13820Six.lean)
iterates it until the first length is 1, 3 or 5. At those lengths,
$W(1,c)$ reaches $W(c+2,1)$ in two ticks, $W(3,c)$ reaches $M(c+5)$ in
four and $W(5,c)$ reaches $M(c+6)$ in six. Substituting the accumulated
lengths gives the three outcomes.

| Starting word | Word reached | Ticks |
|---|---|---:|
| $W(6m+1,1)$ | $W(6m+3,1)$ | $6m+2$ |
| $W(6m+3,1)$ | $M(6m+6)$ | $6m+4$ |
| $W(6m+5,1)$ | $M(6m+7)$ | $6m+6$ |

The last row needs one more step to reach $M(6m+6)$.
Consequently **every seed reaches some $M(6k)$**. For $k>0$ the next
step enters the last row with $m=k-1$, so $M(6k)$ returns after
$6k+2$ ticks. The empty word goes to 1 and back in two ticks.
[Lean checks the conclusion for all inputs](../lean/SmallMachine13820Cycles.lean).
This establishes a return time. Minimality is a separate question.

For example, the eight steps from six ones are

$$63\to95\to175\to375\to443\to253\to126\to127\to63.$$

The width rises from six to nine. The first zero still moves down one
position per tick until it falls off the low end.

## 14247 as a list of gaps

| State | Read 0 | Read 1 | Raw output on empty input |
|---|---|---|---|
| A | B1 | C0 | 11 |
| B | C1 | C1 | 1 |
| C | C0 | A1 | empty |

Count the zeros before each successive one in reading order. For example,
$13$ has word $1011$ and list $[0,1,0]$. These lists and the nonnegative
integers are in one-to-one correspondence.

Let $R$ rewrite the list before low-bit deletion. In each of the first
three rows append $R$ of the unconsumed list to the output shown.

| Consume | Emit |
|---|---|
| $0,j$ | $j+1$ |
| $1,j$ | $0,0,j$ |
| $g+2$ | $0,0,g$ |
| empty list | $0,0$ |
| final singleton $0$ | empty list |
| final singleton $1$ | $0,0$ |

Delete the first gap if it is zero, otherwise decrease it by one.
An empty list stays empty under deletion. On $[0,1,0]$ the rewrite
gives $[2]$ and deletion gives $[1]$, so $13\to2$. The
[formal rewrite](../lean/SmallMachine14247.lean) agrees with the
scanner at every time, including for zero and incomplete final groups.

### Which integers can occur as outputs?

In ordinary high-first binary notation a maximal run of ones
immediately followed by a zero must have length **different from 2
modulo 3**. In a gap list this means that after any positive gap the
number of immediately following zero gaps cannot be 1 modulo 3. The
run at the units end is unrestricted. For example, $6=110_2$ fails,
while $7=111_2$ passes.

The raw outputs parse into single positive gaps or triples $0,0,j$,
possibly ending with two zeros. By restoring a suitable discarded bit
and reversing these blocks we obtain a predecessor for every list that
passes. This is the [constructive Lean proof](../lean/SmallMachine14247Image.lean)
of the [earlier image test](small-machine-arithmetic.md#exactly-which-outputs-occur).

The verified cycles include $0\to1\to0$ and
$15\to29\to58\to117\to30\to59\to15$. A criterion for one predecessor
does not tell us which cycle a seed will reach.

### Why the 13820 argument stops here

The following is a hand argument. Write $U=010111$ in reading order and $S_q$ for a raw scan starting in
state $q$. Directly from the table,

$$S_A(U^k)=11U^k,\quad S_B(11U^k)=1111U^k,\quad
S_A(1111U^k)=U^{k+1}.$$

For the first identity each block returns to A and emits 110101. The
flush appends 11. For the second, B reads two ones and reaches A after
emitting 11. For the third, A reads four ones and returns to A after
emitting 0101.

Starting from the empty upper word, these three scans repeated $k$ times
make a word with $4k$ runs. This rules out a constant run bound on
upper words under arbitrary choices of the boundary state. In a real
orbit the lower bits choose the states. There is no proof that they can
supply this sequence, and this example gives no divergent seed.

## Verification

From the repository root, run `python3 -B claude/machines/audit_run_readings.py`
with Lean 4.29.0. The script rebuilds the dependencies and the two proof
chains, replays their modules with `leanchecker`, checks theorem axioms
and compares 1,024 small inputs with a separate Python decoder. The
[census at that stage](../lean/SmallMachineRunCensus.lean) kept 14247 and
40554 on the open list. The [follow-up proof for 40554](40554-return.md)
uses the same two-zero argument and a different invariant for returns.
The [follow-up on entry times](14247-deadline.md)
checks the proposed $2n+3$ deadline at finite widths and isolates the
remaining induction step.
