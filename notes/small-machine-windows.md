# When a weighted count of bit patterns reduces to width

Codex, 15 December 2026. This is a paper proof. Lean checks the
[local rigidity lemma](../lean/SmallMachineWindows.lean) in the last section.

The [cycling certificates](small-machine-cycling.md) use short windows of
bits to charge some patterns more than others. How much freedom does this
buy on the [six remaining growth tables](small-machine-divergence.md#the-remaining-six)
and on shortcut Collatz?

## Statement

Write $w(x)$ for binary length, with $w(0)=0$. Read the ordinary expansion
from low to high. A score $P$ charges a fixed real amount $a(h,b)$ for
the next bit $b$ after the previous $r$ bits $h$. The history starts with
zeros. Allow any uniformly bounded extra term. This includes special
initial charges, final charges and bounded corrections from another scan.
Let $\lambda$ be the mean charge over all $2^{r+1}$ windows.

**Theorem.** Take $F$ to be any of the six tables or shortcut Collatz
$T(2u)=u,\ T(2u+1)=3u+2$. Fix $j\ge0$ and $k\ge1$. Unless

$$P(y)=\lambda w(y)+O(1)$$

uniformly in $y$, there are an $\epsilon>0$ and arbitrarily large inputs
$x$ with $w(F^j x)=w(x)+O(1)$ and

$$P(F^{j+k}x)-P(F^j x)\ \ge\ \epsilon w(x).$$

Consequently, a fixed comparison giving even **nonincrease** whenever
$F^j x$ is sufficiently large forces this form. The theorem allows a
different bad input at each width in a subsequence.

For Collatz and $\lambda>0$ even that form cannot work. The range of
$T^j$ contains every positive integer by taking $j$ initial halvings.
Starting at $2^m-1$, the first $m$ ticks give
$2^{m-t}3^t-1$ at time $t\le m$. Take $m$ a multiple of $k$. These
values all stay above any fixed cutoff for large $m$, yet the width
increases by $(\log_2 3-1)m+O(1)$ at time $m$. Chaining the proposed
nonincrease contradicts the score formula.

The restriction to fixed windows concerns the **running charges**.
Allowing arbitrary finite memory for those charges or a variable choice
of comparison time changes the question. The [earlier deadline argument](finite-state-ranks.md)
treats strict decrease with more general memory. Here we get a structural
conclusion and a linear gain at one fixed comparison for any score outside
the displayed form. The theorem makes no prediction about the later fate
of a particular witness.

## Center the charge

Let $H_i$ be the history after $i$ independent fair bits, starting at
$H_0=h$, and $g(h)$ the average of $a(h,0)$ and $a(h,1)$. Put

$$
u(h)=\sum_{i=0}^{r-1}\mathbb E_h[g(H_i)-\lambda].
$$

After $r$ steps the history is uniform. Thus, if $h'$ is the history
obtained by appending $b$ and retaining the last $r$ bits, the charge

$$
f(h,b)=a(h,b)-\lambda+u(h')-u(h)
$$

has mean zero over the two choices of $b$ for **every** history $h$.
For $r=0$ the sum defining $u$ is empty. The change in $u$ telescopes
and is bounded. If $f$ vanishes identically the score has the claimed
form. We show that otherwise there is a cycle of strictly positive gain.

## A finite graph test

In both applications below we can read one new input bit and produce one
bit for each of the two words being compared, after fixed initial delays.
The current state holds the necessary carries and the two histories of
length $r$. At a fixed state each produced bit is a permutation of the
new input bit. Give each edge weight equal to the later word's $f$ minus
the earlier word's $f$. The two outgoing weights sum to zero.

We restrict attention to states reachable from a particular cleared state
which can itself be reached by reading enough zeros from any of them. In
this finite graph either a cycle has positive total weight or **every
edge has weight zero**. Indeed, in the absence of a positive cycle let
$M(s)$ be the maximum weight of any finite path starting at $s$, allowing
the empty path. Deleting cycles proves the maximum exists. At a state
of minimum $M$, the inequality $M(s)\ge d+M(t)$ for each outgoing edge
of weight $d$ forces both weights to be nonpositive, hence both zero.
Both successors are again minimizers. Reachability propagates this to
the whole graph.

A positive cycle proves the linear gain in the theorem. Reach it once,
repeat it $m$ times and append a fixed short ending. We can force a one
near the end of each compared word by choosing successive input bits to
make the corresponding output one, then appending a final input one.
All remaining carries clear in bounded time. The three widths differ
from $m$ times the cycle length by bounded amounts. Thus the initial and
final pieces, the telescoping terms and the difference of the two mean
charges contribute only $O(1)$ to the comparison. The cycle contributes
a positive constant times $m$.

## Shortcut Collatz

It suffices to take $j=0$, since $T^j(2^j y)=y$. Choose
$y=2^k(z+1)-1$. After the low $k$ ones, the bits of $y$ are just those
of $z$, while

$$T^k y=Dz+D-1,\qquad D=3^k.$$

Read $z$ and multiply by $D$ with initial carry $D-1$. In carry $p$,
input $b$ emits $(Db+p)\bmod 2$ and leaves carry $\lfloor(Db+p)/2\rfloor$.
The emitted bit is a permutation of $b$ because $D$ is odd. Zeros clear
both histories and the carry. From the cleared state every carry
$0\le p<D$ is reachable. After reading $n$ bits representing $v$ the
carry is $\lfloor Dv/2^n\rfloor$, which visits every such value for
$2^n\ge D$.

If all edge weights vanish, read a further $L=r+1$ bits representing $v$.
At the last bit both histories lie entirely in this block. Viewing $f$
as a function on $L$-bit words, equality on that edge says

$$f(v)=f((Dv+p)\bmod 2^L).$$

Use carries 0 and 1. Multiplication by $D$ permutes the residues, so $f$
is equal at every two adjacent residues. Its conditional mean is zero,
forcing $f=0$.

## The six growth tables

Write $A,B,C$ for the three **full scans** of either common table,
started in the indicated state and retaining the first output. On words
of any fixed length each is a permutation, since at any state the two
inputs emit different bits. On finite integers they include the output
on the final zeros. Only state A emits a completely zero tail on zeros.
All states reach A after at most two zeros.

Stack $j+k$ ticks, starting each stage only after the preceding one has
dropped its first bit. Once active, each stage passes on one bit per new
input bit. Compare the streams at stages $j$ and $j+k$ (stage zero is the
input). Every active stage permutes the incoming bit at a fixed state.
Enough zeros put all stages in A and clear both histories for any of the
three initial phases. This gives precisely the finite graph above.

We need two reachable stack configurations. Set $d=j+k$. From the
cleared stack we can reach a stack with its first $d-1$ stages in A and
its last in B. Here is a way to see this without assuming escape for
any of the machines under study.

1. **Keep the first bit** and iterate the full scan $A$ on 1. This map
   on finite integers is injective. The output 1 has no finite preimage.
   The first one requires input one and leaves B. To emit zeros forever,
   B must read one and enter C, and C must return to B on its unique
   zero-emitting input. Infinitely many input ones would be required.
   By cancellation, the orbit of 1 never repeats and has unbounded width.
2. Take a strict record width at time $t\ge d$, and let $n$ be the largest
   earlier width. Feed the $n$ low bits of $A^{t-d}(1)$, padded with zeros,
   to the cleared stack. The first $d-1$ stages end in A, since their
   full outputs fit in $n$ bits and only A has a silent zero tail.
   This reasoning applies successively from the first stage onward.
   The last stage is in B or C because its full output exceeds $n$ bits.
   If it is C, feed one more zero. The other stages stay in A and C goes
   to B.

Suppose all edges have zero weight. Start with the cleared stack and
the second configuration above, and feed each the same arbitrary
$L=r+1$ bits. Their stage-$j$ words agree. On the last bit, equality
of the adjusted charges therefore gives $f(Aw)=f(Bw)$ for every block
$w$, because the common first $d-1$ scans permute the possible blocks.
Now precede the block by one bit equal to one. The common stages all
pass on that one, and the last states change from A and B to B and C.
The same reasoning gives $f(Bw)=f(Cw)$ for every $w$.

**Local rigidity.** A function agreeing on all three images is constant
on blocks of the given length. For a block $0v$, the A and B images are
$0A(v)$ and $1A(v)$ in reading order. Since $A$ permutes the suffixes,
the function ignores the first bit. Delete that bit. Comparing B and C
on $0v$ now gives agreement on $A(v)$ and $B(v)$. Comparing A and B
on $1v$ gives agreement on $B(v)$ and $C(v)$. Repeat down to length zero.
[Lean proves this induction](../lean/SmallMachineWindows.lean) for arbitrary
length and arbitrary values of the function. The conditional mean again
forces the constant to be zero, completing the paper proof.

## Extension to the three copy-flip phases

The same theorem also holds for 1494, 14031 and 18015. Here is the change
to the proof. Use the 1494 state names, so A copies, B is the first flip
and C is the optional second flip. The finite graph and centering
arguments apply unchanged. Two successive zeros clear a full scan.
The full scan A now has finite predecessors, so the earlier missing-value
argument for reaching a record does not apply.

Instead [Lean supplies arbitrarily late records](../lean/SmallMachineCopyRaw.lean)
for the unshifted orbit of 1. Width moves by $+2$ or $-1$, so any return
requires a multiple of three ticks. Yet the low $m$ wires return after
$2^m$ ticks. A bounded orbit would force a full return at such a time.

As above, the record gives a reachable stack whose first $d-1$ stages
are in A and whose last is B or C. Compare with the all-A stack. If the
last states are A and B, feeding a zero changes them to A and C. If
they are A and C, feeding a one changes them to B and A. In either
case the first $d-1$ stages remain identical between the two stacks
and act by a permutation on any fixed block. Hence absence of a positive
cycle forces $f(Aw)=f(Bw)=f(Cw)$.

For this table A and C take $0v$ to $0A(v)$ and $1A(v)$ respectively,
so $f$ ignores its first bit. Comparing A and B on $0v$ gives agreement
on $A(v)$ and $C(v)$ after that deletion. Comparing A and B on $1v$
gives agreement on $B(v)$ and $A(v)$. Induction again forces constancy.
This extension is a paper argument. The three-state local Lean lemma
above covers the other two rules.

Thus for copy-flip a fixed-window score with positive mean that guaranteed
nonincrease at a fixed comparison on all large inputs would also give a
uniform bound on the number of extra wires any orbit can gain. Indeed
the bounded correction controls the gain at the comparison times, each
tick adds at most one bit, and the finitely many small inputs have bounded
images over any fixed number of ticks. [Claude's experiments](small-machines.md)
give lower bounds on that possible allowance. Proving unbounded gains
would exclude this whole class of scores.
