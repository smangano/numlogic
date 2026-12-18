# Removing the last one in the controlled parity window

Consider the low graph of the **carry-switch family**. We want to get
from a window with one odd input to an empty window. This is one part
of the [return problem](switch-one.md). An empty window need not mean
residue zero, and reaching zero says nothing here about the weight earned
on the way.

## A gap in possible fastest times

Write $k\ge5$, $Q=2^k$, $r=\lfloor k/2\rfloor$ and
$L=\lceil k/2\rceil$. A pair has two shortcut Collatz ticks. Let $T$
halve an even input and take an odd input to $(3x+1)/2$. The first tick
can add $aQ/2$ after applying $T$, where $a$ is zero or one. The
second tick has no control. Reduce each tick modulo $Q$. Control one
is mandatory when $G(x)=1$, meaning $x$ is odd and $3x+1\ge2Q$.

Let $P_j(x)$ be the parity of $T^j(x)$ without controls. The $L$ slots of
the window, in order, are

| Width | Window |
|---|---|
| $2r$ | $P_0,P_2,\ldots,P_{2r-2}$ |
| $2r+1$ | $G,P_1,P_3,\ldots,P_{2r-1}$ |

Let $F$ be the sum. An **encounter** means the window is $010\ldots0$.
Use the ordinary policy of choosing control $P_k(x)$ when free and one
when forced. This chooses the delayed parity zero whenever possible.
Let $Y$ be the successor under this policy. Test whether

$$
G(Y)=1\quad\text{and}\quad P_k(Y)=0.
$$

**Theorem ([Lean](../lean/SmallMachineSingleTime.lean), `gap`).** At an
encounter where the test fails, the ordinary policy empties the window
within two pairs. If the test passes, **every** legal route to an empty
window takes at least $r+1$ pairs, even with no cap on $F$.

The reason is that the final $r$ controls of any successful route are
determined, once the residue at the start of this suffix is given.
For a shorter route this applies to its entire length. A control first
affects the parity $k$ ticks later, appending a bit $b$ at the end of
the window. Any one appended in the final $r$ pairs would still be
counted at the endpoint. The only way to append zero is to use
$a=P_k(x)$. When the guard forbids this choice there is no such route.
This proves the [suffix theorem](../lean/SmallMachineSingleTime.lean)
for **any initial count**.

At an encounter the first control is free. If the test passes, the
ordinary second control has to append one. If it fails, the first two
ordinary controls clear the window. At odd widths, a free successor
already clears it on the first pair. The exact balances are given below.

## The first possible long time is attained infinitely often

For every $m\ge1$, the following starts have $F=1$. Their shortest
time to an empty window **and** to residue zero is $r+1$ pairs.

| Width | Start | Controls in time order | Maximum allowed $F$ |
|---|---|---|---|
| $6m$ | $(Q-10)/9$ | $0,1$ followed by $r-1$ ones | 2 |
| $6m+3$ | $(8Q-10)/9$ | $1,0$ followed by $r-1$ ones | 1 |

These are integers since $2^6\equiv1\pmod9$. Their first $k$ parities
are 011 followed by zeros. In the even case $T^3(x)=Q/8$, in the odd
case $T^3(x)=Q$. The ordinary policy reaches a forced $Y$ with
$3Y+1=5Q/2$ or $2Q$ respectively. Both have $P_k(Y)=0$, so the lower
bound applies. [Lean verifies the arithmetic](../lean/SmallMachineSingleStart.lean).

The displayed controls take the other first edge. Two pairs bring
both families to $5Q/16$. After $j$ pairs, for $2\le j\le r$, the
residue $x_j$ satisfies

$$
3x_j+Q/4^j=Q.
$$

Before $j=r$ it is a multiple of four. The next pair with control one
takes it to $(x_j+Q)/4$, preserving the formula. For $j=r$ the last term
$Q/4^r$ is one or two. The next control one gives residue zero in both
cases. [Lean proves the route, count cap and optimality](../lean/SmallMachineSingleFamily.lean)
in `families` and `Route.sound`.

At width six the ordinary policy cycles through $6,53,24,6$.
The shortest escape is

| Pairs elapsed | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Residue | 6 | 5 | 20 | 21 | 0 |
| $F$ | 1 | 2 | 1 | 1 | 0 |

[No cap-one path escapes that cycle](../lean/SmallMachineSingleSix.lean).
At width nine the second family gives $454,213,160,168,170,0$ under
cap one.

## Extending the same parity word one bit at a time

These two families belong to **one sequence of lifts**. At each width
$k\ge5$ prescribe $P_0P_1\cdots P_{k-1}=0110\ldots0$. Take the least
nonnegative solution $x_k$ of $9x_k+10\equiv0\pmod{2^k}$. The first
three ticks take it to $(9x_k+10)/8$. The remaining prescribed ticks
are all even. Since nine is invertible modulo $2^k$, the next seed
is either $x_k$ or $x_k+2^k$.

Write $9x_k+10=d_k2^k$. The six powers of two modulo nine give the
following complete table. The optimum is over **all legal paths**,
with no cap imposed in seeking a shorter route.

| $k\bmod6$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $d_k$ | 1 | 5 | 7 | 8 | 4 | 2 |
| Minimum pairs to $F=0$ | $r+1$ | 1 | 2 | $r+1$ | 2 | 1 |

The long cases are exactly the optimal routes above. In the other
four cases the ordinary first edge reaches a free successor. At odd
widths this clears the only one immediately. At even widths the one
still has to pass through the first slot, and the second pair clears it.
[Lean verifies the lifts and all six times](../lean/SmallMachineSingleLift.lean)
in `lift`, `pattern`, and `exact_time`.

| Width | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Seed | 6 | 6 | 70 | 198 | 454 | 454 | 454 | 454 |
| Minimum pairs | 1 | 4 | 1 | 2 | 5 | 2 | 1 | 7 |

The last four columns show a jump from one pair to seven with the
integer held fixed. The extension changes the switch position and
which parities the window counts. This is a statement about a family
of controlled machines. The ordinary Collatz orbit of 454 is the same
in all four columns.

## Why there are two return times

The count balance for one pair with actual first and middle parities
$p,q$, delayed parity $b$ and new guard $G'$ is

$$
\Delta F =
\begin{cases}
 b-p & (k=2r),\\
 (b-G)+(G'-q) & (k=2r+1).
\end{cases}
$$

Under the ordinary policy $b\le G\le p$ and $G'\le q$. The latter
holds because an even middle halves to a value below $Q/2$. Thus the
ordinary policy never increases $F$. As long as $F$ stays one, the
window rotates. A start with $F=1$ therefore empties or reaches an
encounter within $L-1$ pairs.

If the test passes, there are two routes from this encounter to
another encounter.

* **A** follows the ordinary policy for $L$ pairs. The first pair
  appends zero. The next entrance is forced and appends one.
* **B** changes the first control, then follows the ordinary policy
  for $L-2$ more pairs. Since the first ordinary successor was forced,
  the other successor is [free](../lean/SmallMachineSpacing.lean).
  The new one enters a pair earlier. At even width the first
  edge raises $F$ to two and the next edge brings it back to one.
  At odd width the new guard is zero, offsetting the extra one
  immediately.

Until the next encounter the remaining slots to be read are zero.
The two return times are $L$ and $L-1$. The endpoints can be tested
again with exactly the same rule.

**Theorem ([Lean](../lean/SmallMachineSingle.lean)).** Use cap two at even
width and cap one at odd width. If a single-one start cannot reach
an empty window, there is a nonempty set of encounters passing the
test and closed under **both** A and B. Theorems `encounter`, `closed`
and `reduction` prove this, and `criterion` gives a finite search
certificate whenever each candidate eventually fails on some branch.
The theorem `splice` combines this conclusion with a separate solution
from every empty window to residue zero under cap two.

**At odd width the converse also holds under cap one.**
[Lean proof](../lean/SmallMachineSingleOdd.lean), `exact_test`.
At a free entrance with $q=0$ any other choice appends one and breaks
the cap. At a forced entrance there is only one control. Thus a closed
set of surviving encounters traps every legal path respecting cap one.
At even width one can use the spare slot elsewhere, so we have only the
sufficient escape criterion there. A cap-one obstruction at odd width
would still leave cap two to investigate.

## Computation through width 54

A surviving encounter has $P_1=P_2=1$, since the next entrance is
forced and must have an odd preceding middle. The remaining free
positions in the first $k$ parities are the odd indices from 3 on at
even width, and index 0 plus the even indices from 4 on at odd width.
At odd width also check $G=0$. This gives at most $2^{r-1}$ and
$2^r$ candidates respectively. The [enumerator](../claude/machines/switch_encounters.cpp)
converts a word with ones at $t_0<t_1<\cdots$ to its unique residue by

$$
x\equiv-\sum_j 2^{t_j}3^{-j-1}\pmod Q.
$$

This follows by expanding $QT^k(x)$ and dividing by the odd multiplier
modulo $Q$. Every word gives a different residue since the first
differing term has strictly smaller power of two than all later terms.
The checker uses unsigned arithmetic. To read $P_k$ it evaluates chunks
of 12 shortcut steps using the low 12 bits and the multiplier determined
by them. Any discarded multiples of $2^{64}$ remain even throughout the
remaining ticks, since $k\le60$ in the implementation.

Define depth zero for a failed test. Otherwise depth is one plus the
smaller of the two successor depths. The depth counts **moves between
encounters**. It need not count the fastest route using other controls.

| Least moves to failure, widths 5–54 combined | Surviving encounters |
|---:|---:|
| 1 | 27,130,209 |
| 2 | 214,072 |
| 3 | 16 |
| 4 or more | 0 |

Thus **every** single-one start in this range reaches an empty window
in at most $(L-1)+3L+2=4L+1$ pairs with the indicated cap. This is an
exhaustive computation outside Lean. The [width-44 example](../lean/SmallMachineSingleSix.lean)
$x=1053176558862$ has depth exactly three by kernel evaluation.
Always taking A gets stuck on cycles at widths 6, 8, 29, 37, 38 and
47. Always taking B gets stuck at 18, 24, 32 and 44. Each detected
cycle was a fixed point of that move and exited immediately after
switching moves.

[Further work on common words](switch-return-words.md) extends the
successful range through width 57. At 70 and 90 a B fixed point can
survive switching to A, so the immediate escape observed above has a
finite range.

No bound on depth for arbitrary widths is known here. In particular the
[local matching obstruction](switch-single.md) shows why the earlier
proof for two ones cannot be completed just by extending the same local
parity comparison to a larger fixed depth. That construction does not
rule out an argument using the full return maps A and B.

## Reproduction

Run from the repository root.

```sh
python3 -B claude/machines/audit_single.py
c++ -O3 -std=c++17 claude/machines/switch_encounters.cpp -o /tmp/encounters
/tmp/encounters 5 54 > /tmp/encounters.txt
python3 -B claude/machines/audit_single.py --replay /tmp/encounters.txt
python3 -B claude/machines/switch_single.py
```

The first command rebuilds the Lean modules and audits their axioms.
The replay checks all residues directly through width 18, the printed
witnesses and cycle exits, and the aggregate counts. It also replays
both optimal families for $1\le m\le50$ and checks the six cases through
width 300. The last command checks
the separate local matching construction.
