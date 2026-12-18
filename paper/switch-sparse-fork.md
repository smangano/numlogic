# Two returns with opposite first moves must pay at least 39 odd ticks

Consider the [carry-switch encounter graph](switch-encounters.md) at
width $k\ge5$. By a **fork** we mean two nonempty passing paths from
the same encounter $x$ back to $x$, one beginning with A, the other
with B. A test must pass at every visit, including the last one.
A [trap implies a fork](switch-two-loops.md). A fork by itself does
not imply a trap.

**Exclusion by exhaustive computation and mathematical reduction.**
At every width, with no restriction on either path length or the
number of states visited, the two paths together must contain at
least **39 odd inputs**. Count both ticks of each pair, and charge
shared portions once per traversal. This is a necessary condition.
We have no example of a fork, and no exclusion at unbounded cost.

## Only three observations are needed for this test

Write $s(x)$ for the actual number of odd inputs if we take B at $x$,
even when the path we are studying chooses A. Write $y=A(x)$ and
$z=B(x)$. The two paths require all three encounters to pass. In
fact a fork would require **both**

$$
\max(s(x),s(y),s(z))\ge11,\qquad
F=2s(x)+s(y)+s(z)\ge39.
$$

The letter $F$ here denotes the displayed sum, separate from the
count of occupied slots in a controlled window. There are two cases.

* If each loop has at least two moves, the cost of the first two
  moves on each side is at least $F$. A has the same input parities
  as B over their common length, followed by one more pair.
* If one loop is a single move and the combined cost is at most 38,
  the fixed move costs at most 20. The two initial costs differ by
  at most one when both children pass. The
  [even](switch-fixed.md) and [odd](switch-fixed-odd.md) searches
  list all 16 such fixed points over all widths. In each case the
  other choice fails at once or every continuation of that choice
  fails one move later. It cannot start a passing return.

[Lean checks the cost reduction](../lean/SmallMachineForkCost.lean) in
`charge` and `alternatives`. There is also a consequence inside any
closed recurrent set. Every state there has a fork. Choose the child
with higher $s$, then take B. The sum of the two charges is at least
$\lceil39/2\rceil=20$. Given the local bound, `heavy_path` constructs
a passing path with at least $20m$ odd ticks in $2m$ moves for every
$m$. This is an existence statement about a path. The [half bound](switch-odd-upper.md)
can select a different path and allows many more than ten odd ticks
per move at large width.

## What was checked

At widths 5 through 57, [earlier enumeration](switch-two-loops.md)
found no start with two different first moves that can both survive
six moves. Repeating either loop would give such a continuation.
For every width **from 58 onward**, the following are the results
before requiring either path to return. The input to the search is
a bound on odd counts. The width is an output.

| Restriction | Raw rows | Distinct starts passing both moves | First depth by which every word fails |
|---|---:|---:|---:|
| Maximum of the three counts at most 10 | 954 | 23 | at most 4 |
| $F\le38$ | 3,970 | 103 | at most 7 |

For the second row the first failure depths, maximized over the
choices at each start, have the following distribution.

| Depth | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Starts | 67 | 29 | 5 | 0 | 1 | 1 |

For example, at width 65 take $x=2152930666306756294$.
The three counts are $8,12,10$ and $F=38$. Both A and B pass.
Only AA and BB pass twice, and only AAB passes three times.
AABAAA still passes, then **both** extensions fail. A test of just
the immediate children would have missed the reason this start
cannot return.

[Lean](../lean/SmallMachineSparseFork.lean) checks the 23 starts in the
first row individually and proves that none has **any** nonempty
passing return. Indeed a single return could be repeated to survive
every finite depth. The second row uses Python for the final path
test. Completeness of both lists depends on the enumeration below,
outside Lean.

## How to follow two branches without choosing a width

Let $T$ be ordinary shortcut Collatz. Put $e=k\bmod2$,
$n=\lfloor(k-1)/2\rfloor$, $P=2n$ and $Q=2^k=C2^P$, with $C=4$
at even widths and $C=2$ at odd widths. B takes $n$ pairs and A takes
$n+1$. Start a moving observation of $P$ ordinary ticks at the current
pair entrance $X$. Record $H=T^P(X)$ and its number $s$ of odd inputs.
The ordinary free control is the parity of $T^{2-e}(H)$.

For a pair with control $a$, middle $m$, next entrance $X'$ and
wraps $c,w$, put $p=X\bmod2$ and $q=m\bmod2$. Then

$$
m=T(X)+(a-2c)Q/2,\qquad X'=T(m)-wQ.
$$

Transport the first correction across the remaining $P-1$ ticks.
The two letters appended at the far end of the moving window are
$r,u$. The update is

$$
\begin{aligned}
v &= T^{P-1}(m)=H+(a-2c)C3^{s-p},\\
r &= v\bmod2=H\bmod2,\qquad u=T(v)\bmod2,\\
s' &= s-p-q+r+u,\\
H' &= T^P(X')=T^2(v)-wC3^{s'}.
\end{aligned}
$$

The exponent on the last correction is the **new** odd count.
It changes as the observation moves from the parent into a child.
[Lean](../lean/SmallMachineLookahead.lean) proves these updates, the
observation length and the interpretation of $s(x)$ in
`advance`, `shift`, `window` and `cost`. The theorem `observation`
also gives the forced letter from a middle as the parity of its
ordinary iterate at the modulus width.

During the first $n$ pairs the input bits $p,q$ agree between
the two arms because a control first affects parity $k$ ticks later.
Number columns from zero. A passing encounter has both bits at
offsets 1 and 2 set. Its remaining constrained positions are zero.

| Width | Common input and each child's first $n$ pairs | Extra pair between the common input and A's child |
|---|---|---|
| Even | $p=[i=1]$, $q_0=1$ | $01$ |
| Odd | $q=[i=0]$, $p_1=1$ | $(H_0\bmod2),0$ |

Here $H_0=T^P(x)$. At even width the extra pair agrees with the first
pair of B's passing child. At odd width its first parity agrees with
the start of B's child, and its second is the zero inserted by the
first free A control. Thus B emits its child's pairs from column zero.
A emits the extra pair first and then its child's pairs. A consumes
that extra input pair at the end to emit the last pair of its child.

Use the [encounter policies](switch-return-words.md). B complements
the first free control. In column one A has ordinary bit zero and is
forced to take $a=c=1$. All other controls use the ordinary bit.
At a free pair $c\le ap$ and $w\le q$. Trying all these possibilities
can add spurious histories, which are discarded by exact replay.

## Bounds, stopping and checking the histories

Start with $S=s(x)$ and $D=3^S$. The initial search interval is
$1\le H_0\le CD+6$. At each later entrance use
$1\le H\le C3^s+6$, $3\nmid H$ and $1\le v\le2C3^{s-p}+6$.

To see the bounds, the ordinary affine constant starts at zero and
updates in a pair to $(3^{p+q}\delta+3^qp+2q)/4$. At even width
the exceptional pair has $p=1$, at odd width it has $q=1$.
Successive exceptional columns are at least $n$ apart. Every other
pair preserves both intervals $[0,2]$ and $[0,23/4]$. One exception
sends the first interval into the second. For $v$ the unpaired first
tick contributes at most $1/2$ before the remaining pairs. Every
window for $H$ contains an odd input, by the two compulsory positions
and the extra pair in the table. After an odd ordinary tick the value
is a unit modulo three and remains one. A zero $v$ could not give
positive $H'$.

At even width the [initial range test](switch-common.md) also applies
without a return. A forced ordinary successor requires either
$x<Q/3$ or $x\ge(8Q-10)/9$. Since $4D/Q\le27/16$, keep only
$H_0\le4D/3+5$ or $H_0\ge32D/9-2$. For $S\ge3$ the last odd
input is a middle tick followed by whole even pairs, so $H_0$ is
2 modulo three.

The algorithm spends the common input count as it goes. On each arm
the exponent is the remaining count plus the number of emitted ones.
For the child cost of A discount the extra pair. On reaching zero
remaining input count at column $i\ge2$, try ending with $n=i$ and
$k=2i+2-e$. **Also continue with more zero pairs.** A necessary
integer test for the parent at an ending is

$$
Dx=4^nH_0-N_n,\qquad N_0=0,\qquad
N_{i+1}=3^{p+q}N_i+4^i(3^qp+2q).
$$

Track this equation modulo $D$. For each emitted row the Python
checker recovers $x$ from $H_0$ in reverse tick order by replacing
$t$ with $(2t-b)/3^b$ for each input bit $b$. It checks divisibility,
the actual controls and wraps, the three encounter tests and the
actual costs, deduplicates, then follows every continuation to failure.

### Why an unbounded string of zeros cannot evade the search

After column two, examine consecutive columns where both the common
input and the B output are $00$. The B exponent $s$ is constant and
at least two. There are no wraps and $4H'=H+C3^s a$. Thus $C$ divides
$H$ at every such column. Between consecutive such starts, $g=H/C$
satisfies

$$
4g'=g+3^s a,\qquad a\in\{0,1\},\qquad
3\nmid g,\qquad 1\le g\le3^s+6.
$$

Write $s=j+2$, $M=3^{j+1}$. After $j+4$ transitions the upper bound
contracts to $M$ by summing the geometric series and using integrality.
Over a further $3^j$ transitions, repeated cubing gives
$4^{3^j}=1+Mu$ with $u\equiv1\pmod3$. The two ends agree modulo $M$
and lie in $[1,M]$, hence are equal. The same equation modulo $3M$
would then force this value to be divisible by three, impossible.
[Lean verifies the arithmetic](../lean/SmallMachineSilent.lean) in `limit`.
Thus the run has at most $s+2+3^{s-2}$ columns. At fixed budgets
there are only finitely many columns containing a one and finitely
many exponents. The implementation aborts the entire calculation
if its storage limit of 600 columns is reached. The deepest visit in
either main run was 48.

## Reproduction

Run from the repository root with Lean 4.29, Python 3 and a C++17 compiler.

~~~sh
python3 -B claude/machines/audit_sparse_fork.py
clang++ -O3 -std=c++17 -ftrapv claude/machines/switch_sparse_fork.cpp -o /tmp/sparse
python3 -B claude/machines/audit_sparse_fork.py --binary /tmp/sparse
~~~

The [Lean audit](../claude/machines/audit_sparse_fork.py) builds
from source and checks 61 declarations. The [enumerator](../claude/machines/switch_sparse_fork.cpp)
takes the minimum width and either a maximum (2 through 10) or a
combined budget (11 through 38). The audit also compares a separate
direct parity enumeration through width 36 at maximum 8 and through
width 30 at combined budget 24, with 11 and 3 positive cases respectively.
The earlier finite-width and fixed-point calculations have their own
reproduction commands in the linked notes.

The [two-state calculation](switch-two-state.md) treats a different
quantity, the odd cost of a cycle crossing both states. See also the
[inverse restrictions](switch-inverse.md) and [forbidden mergers](switch-merge.md).
None of these arguments gives an upper bound on $F$ independent of
width. That is the obstruction to using this exclusion alone to prove
that opposite returns cannot coexist.
