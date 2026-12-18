# How much of the future survives the last input bit?

Let $w(x)$ be the binary length of $x>0$. For a map $F$, observe the
state just after $w(x)$ ticks. Call this **exhaustion**. Count the odd
inputs to those ticks, denoting the count by $s$. Two finite sets
measure what can happen next.

* $E_F(s)$ contains every possible exhaustion state at this count.
* $L_F(s,h)$ contains the length-$h$ parity words starting at those
  states, including the parity of the exhaustion state itself.

The original width can vary. Counts here concern distinct states or
words. They do not assign probabilities to the seeds.

Use shortcut Collatz $T$, the [alternative five-state machine](five-state-convergence.md)
$U$, and the packed map $G$ that occurs in the convergence proof for
$U$. The map $G$ halves an even input and sends an odd input $p$ to
$p\mathbin{\mathrm{XOR}}\lfloor p/2\rfloor$.

## Exact comparisons

For $s\ge2$ the state counts below hold with no condition on $h$.
For the word counts take $s\ge h+2$.

| Map | Exhaustion states | Possible next $h$ parity words |
|---|---:|---:|
| $T$ | $3^{s-1}$ | $2^h$ |
| $U$ | $2^{s-2}$ | $2^{\lfloor h/2\rfloor}$ |
| $G$ | $2^{s-2}$ | $2^h$ |

At $s=1$ each image is a singleton. The word counts for $U$ already
hold at $s\ge\lfloor h/2\rfloor+2$. Define the rate to be
$\lim_{h\to\infty}\log_2 |L_F(h+2,h)|/h$. The rates are respectively
$1,1/2,1$. This rate counts possible words across inputs. It gives no
entropy estimate for one trajectory.

**A limitation on proof methods.** At any fixed $s\ge h+2$, a
predicate on $h$ parity bits that holds for every Collatz input with
that count must hold for every binary word of length $h$. The same
is true of $G$. Yet **every positive input of $G$ reaches 1** and
every input greater than 1 loses width by exhaustion. Thus full
freedom of finite continuations is consistent with a simple proof
of descent. Also, the rate changes when passing from $U$ to its packed
form. Specify the clock before comparing two machines.

For example $24769$ has 15 bits. Under $G$ its first 15 ticks include
eight odd inputs and leave 193, an eight-bit number. The next six
inputs are odd.

$$
193\to161\to241\to137\to205\to171\to254.
$$

The orbit reaches 1 at tick 29. At the same odd count all 64 six-bit
words occur under $G$ and $T$. For $U$ they are exactly the eight
words of the form $0a0b0c$.

## Collatz

[The exhaustion theorem](../lean/BooleanExhaustion.lean) gives
$E_T(s)=\{a:3^s/2<a<3^s,\ 3\nmid a\}$. Exactly half the units
modulo $3^s$ lie in this upper half, by pairing $a$ with $3^s-a$.

Each desired length-$h$ parity word determines one residue modulo
$2^h$. If $4\cdot2^h<3^s$, the upper half contains two consecutive
representatives of this residue. At least one is prime to three.
[Lean](../lean/BooleanExhaustionWords.lean) proves the corresponding word
realization with no delay after exhaustion. The inequality holds
in particular for $s\ge h+2$.

**Additional deduction on paper.** Fix $k$ low input bits representing
$r$, with $s\ge1$ odd ticks among the first $k$ and $A=T^k(r)$.
All of $E_T(s)$ is still possible, even if we allow only even ticks
between tick $k$ and exhaustion. For any desired $a\in E_T(s)$ choose
arbitrarily large $m$ satisfying $2^m a\equiv A\pmod{3^s}$. This uses
the fact that 2 generates the units modulo $3^s$, as in
[Section 2 of the Collatz paper](../paper/collatz-after-the-last-bit.tex).
Put $u=(2^ma-A)/3^s$. For large such $m$, $2^{m-1}\le u<2^m$.
The input $r+2^ku$ therefore has width $k+m$, reaches $2^ma$ at
tick $k$ by the affine lift, then halves $m$ times to $a$. This does
not fix the original width.

## The alternative machine

Put $D(p)=\sum_i p_i 2^{2i}$ for the operation spacing out the bits
of $p$ on even wires. The [two-tick identity](../lean/SmallMachineUSparse.lean)
is $U^2(D(p))=D(G(p))$. The second tick always reads an even input.

The exact state descriptions are

$$
\begin{aligned}
E_G(s)&=\{p:w(p)=s,\ p\text{ has an odd number of ones}\},\\
E_U(s)&=\{2D(p):p\in E_G(s)\}.
\end{aligned}
$$

The top bit is fixed. For $s\ge2$ the total XOR fixes one more bit,
leaving $s-2$ free. Here are both directions of the argument.

**Necessity for $U$.** The [width law](../lean/SmallMachineU.lean) gives
width $2s$ at exhaustion, while the [marker argument](../lean/SmallMachineUFront.lean)
forces the even-indexed wires to be zero there. To check the extra
XOR constraint, take the last odd tick before exhaustion. The marker
is at position $j$ before that tick. It must be lit. Indeed the new
bottom $j$ wires must be zero to allow the remaining halvings. The
odd update then forces the old bits $0$ through $j$ to alternate
$1,0,1,0,\ldots$ starting at the low end. A dark marker directly
above a lit bit violates the marker invariant. Above the marker,
alternate wires are zero. The odd update forms adjacent XORs on the
remaining wires. Their sum modulo two telescopes to the marker bit,
which is one. The remaining halvings preserve this sum.
[Lean proof](../lean/SmallMachineUImageUpper.lean).

**Necessity for $G$.** Every even step costs a bit of width and
every odd step preserves width. Thus $s$ bits remain at exhaustion.
The XOR of a Gray encoding is the original low bit by cancellation.
The last odd step therefore leaves odd weight and subsequent halvings
preserve it. Equivalently, an input $p$ of width $q$ gives $D(p)$ of
width $2q-1$. The last tick of the $q$ pairs is even, so the two
exhaustion states satisfy $U^{2q-1}(D(p))=2D(G^q(p))$.

**Sufficiency for both.** Start at an allowed packed target of width
$s$. Its inverse Gray encoding $v$ has the same width and is odd,
because its low bit is the XOR of the target. If $v$ has odd weight,
it is ready for another inverse step. Otherwise use $2v+1$. This
toggles weight and goes forward by Gray encoding to twice the target,
then by halving to the target. Each inverse construction buys exactly
one odd tick. Repeat $s$ times. No adjustment is needed on the final
inverse. The resulting word has width $q$ equal to the number of
packed ticks, with $q\le2s-1$, because only the extra halvings add
width backwards. Its spread-out input has width $2q-1\le4s-3$.
[Lean construction](../lean/SmallMachineUImageLower.lean).

## Why the languages differ

On packed bits $p_i$ the next bit at position $i$ is
$p_{i+1}\mathbin{\mathrm{XOR}}(p_0\mathbin{\mathrm{AND}}p_i)$.
Specifying $p_0$ and a desired next row therefore determines the
remaining input bits one at a time. Any $h$ prescribed parity readings
can be produced using the lowest $h$ bits. If $s\ge h+2$ there is
room to set the top bit and adjust the total XOR. The inverse
construction makes this a genuine exhaustion state. For $U$ the
extra factor two before $D(p)$ gives the initial zero, and the
second tick of each subsequent pair gives another zero. All other
readings are exactly the packed parities.

Under $G$, an $m$-bit input with $m$ initial odd readings must be 1.
The successive Gray steps force the $m-1$ higher bits to be zero,
by the same triangular bit rule. Thus every larger input has a
halving within $m$ ticks and never regains the lost width.
[Lean language and width proofs](../lean/SmallMachineUImageWords.lean).

## How many observations does it take to distinguish the states?

Let the horizon grow with the odd count. For every real $a>0$ set

$$
H_F(a)=\lim_{s\to\infty}\frac{\log_2|L_F(s,\lfloor as\rfloor)|}{s}.
$$

The limit exists in all three cases. The following formulas are paper
deductions from the preceding results.

$$
H_T(a)=\min(a,\log_2 3),\qquad
H_U(a)=\min(a/2,1),\qquad
H_G(a)=\min(a,1).
$$

For $G$, every word of length $s-2$ occurs, and there are just
$2^{s-2}$ states. Consequently every longer trace also distinguishes
all states. Shorter words occur by truncation. Thus the exact count
for $s\ge2$ is $2^{\min(h,s-2)}$. For $U$ replace $h$ by
$\lfloor h/2\rfloor$.

For $T$ both $2^h$ and $3^{s-1}$ are upper bounds. Below the
threshold $a=\log_2 3$ the condition $4\cdot2^h<3^s$ holds for
all sufficiently large $s$. At or above the threshold,
$2^h>3^s/2$. Distinct exhaustion states then have distinct residues
modulo $2^h$ and distinct parity words by
[parity prefix injectivity](../lean/CollatzDescent.lean). Taking logarithms
gives the formulas, including at the boundary.

The curves measure distinguishable futures, with one bit of information
per binary distinction. The plateau records the size of the state set.
Even a full initial slope of one is consistent with guaranteed descent
at the original width.

## Which logical assertion to test next

Define $R_F(x)=F^{w(x)}(x)$. The word counts above allow a different
seed for every word. A test retaining the same seed is

$$
\forall x>3\quad\exists j\ge1:\quad w(R_F^j(x))<w(x).
$$

It holds with $j=1$ for $G$. For Collatz it is equivalent to the
conjecture. In one direction iterate strict width drops until reaching
$1,2$ or $3$, whose orbits are known. In the other, sampling a
convergent trajectory at these increasing times eventually sees
the trivial cycle. A finite experiment can measure the first such
$j$ by width, recording any unfinished cases separately. The
equivalence alone gives no bound on that waiting time.

This comparison complements the [map of earlier obstructions](hardness-map.md).
It makes no claim about formal independence or the minimal complexity
of an unrestricted convergence proof.

## Verification

Run `python3 -B claude/machines/audit_exhaustion.py`. The script builds
the Lean modules from source, checks the axiom reports, enumerates
all positive inputs through 17 bits for the $U$ images at $s=1,\ldots,5$,
and compares the length-six languages at $s=8$.

The formal statements use even-position wires for $G$, taking two
$U$ ticks per packed tick. Lean checks the exact $U$ image, witness
construction, fixed-count Collatz word realization, forced and free
readings of $U$, full packed word realization, packed descent and
convergence. The counts, the interpretation as rates, the prescribed
low-bit refinement and the final width-test equivalence are deductions
on paper. For the background and prior work on the packed map see the
[earlier review](five-state-prior-art.md).
