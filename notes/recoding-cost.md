# The memory cost of translating one Collatz machine into another

[Five-page working paper with the general proof](../output/pdf/finite-state-conjugacy.pdf)

Can the same small device translate between two machines at every
binary width? We ask the device to read from the low end, write one
output bit per input bit, and translate one tick into one tick. The
output already written is unavailable as working storage.

**Lean-checked result.** Between shortcut $3x+1$ and $5x+1$ there are
exactly two reversible translations at any positive width. One matches
the parities along the two orbits. The other reverses every parity.
At width $4m+2$, **both** require at least $m$ bits of memory after
reading the first $2m$ bits. The designer can choose either translation
and build a different device for each width.
Storing the entire input prefix gives the elementary upper bound of
$2m$ bits at that cut. Thus the minimum memory there grows linearly.

**General Lean-checked result.** For the whole family with positive odd multiplier
and odd integer constant, a single finite-state device works on all
binary streams exactly when the multipliers agree. The arithmetic of
a one-step merger explains why. The result has a sharp limitation.
Changing $3x+1$ to $3x-1$ takes two states even though the positive
integer cycles change.

## What a translator must do

Let $T_{a,c}(x)$ be $x/2$ on even inputs and $(ax+c)/2$ on odd ones.
Write $T_a=T_{a,1}$. At precision $N$, the translation $H$ from $T_3$
to $T_5$ has two requirements.

1. Two inputs agree on their lowest $j$ bits exactly when their outputs
   do, for every $j\le N$. In particular $H$ is a permutation at every
   such width.
2. Translating before or after one tick gives the same lowest $j$ bits
   for every $0\le j<N$.

$$
H(T_3(x))\equiv T_5(H(x))\pmod{2^j}.
$$

One tick consumes one bit of precision. These are statements about
residues, with no overflow rule imposed on an integer orbit.

At one bit $H$ either preserves parity or reverses it. The equation
then specifies what happens to the parity at every tick. A word of
$N$ parities determines one input modulo $2^N$. Indeed, once the
parity is fixed, the map on the remaining bits has odd slope and is
invertible modulo powers of two. This gives a simple recursive rule
for extending the translator one bit at a time. Lean verifies
[existence and uniqueness for each orientation](../lean/CollatzRecodingExists.lean).
The memory bound concerns executing the translation in one pass.

On infinite streams let $Q_a$ record the successive parities of $T_a$
and let $V$ complement all bits. The two maps are $Q_5^{-1}Q_3$ and
$Q_5^{-1}VQ_3$. They also exhaust the continuous conjugacies on streams.
Indeed, composing any one with the inverse of another gives a continuous
self-conjugacy of $T_3$, and [Monks and Yazinski, §1](https://monks.scranton.edu/files/pubs/AutoConjV13.pdf)
identify just two. This uniqueness result concerns functions. The
quantitative bound uses the specified access to input and output.
It does not address multiple passes, irreversible maps or a change of clock.

## A ten-bit example

Read four bits $p$ first. Write the full input as $p+16z$, where
$0\le z<64$. Choose four prefixes by specifying the first four
parities in two blocks, each either even-odd (EO) or odd-even (OE).
Here are two columns of the table of the **remaining six output bits**
for the parity-preserving translator. Each entry is written in decimal.

| $p$ | Parities | $T_3^4(p)$ | $z=0$ | $z=1$ |
|---:|:---:|---:|---:|---:|
| 1 | OE OE | 1 | 63 | 30 |
| 2 | EO EO | 2 | 63 | 50 |
| 6 | EO OE | 4 | 56 | 63 |
| 13 | OE EO | 8 | 22 | 37 |

The device could answer the zero continuation for both 1 and 2 with
the same value. When the next bit is 1 and the rest are zero, it has
to distinguish them. Even these two columns force four memory states.

## Why the lower bound holds

**Step 1. Encode choices in Collatz endpoints.** Put $k=2m$. Choose
OE or EO independently in each of $m$ successive pairs of ticks.
Each of the $2^m$ parity words determines a prefix $p<2^k$. It has
exactly $m$ odd ticks. For all $z$,

$$
T_3^k(p+2^kz)=A_p+3^m z,\qquad A_p=T_3^k(p)<3^m.
$$

The [endpoint bound](../lean/CollatzDigitEnvelope.lean) comes from the
low-word restriction. To see why the $A_p$ are distinct, write $u$
for the value just before the last pair. For OE, $4A_p=3u+1$.
For EO, $4A_p=3u+2$. Reduction modulo three reveals the last choice.
Recover $u$, then reduce it modulo $3^{m-1}$ to discard the effect
of the last two input bits. The same reasoning recovers the earlier
choices. [Lean construction](../lean/CollatzRecodingWitness.lean)

**Step 2. A collision in memory would force a translation symmetry.**
Use $h=n+2$ unread bits with $2^n\ge3^m$. The convenient choice $n=2m$
gives the stated width. Define the table after prefix $p$ by

$$
R_p(z)=\left\lfloor H(p+2^kz)/2^k\right\rfloor\bmod 2^h .
$$

The target also sees $m$ odd ticks, even if every parity is reversed.
For some constant $B_p$ the [translated equation](../lean/CollatzRecodingLift.lean)
gives

$$
H(A_p+3^m z)\equiv B_p+5^mR_p(z)\pmod{2^h}.
$$

Suppose $R_p=R_q$ and $A_q>A_p$. Subtract these equations.
Since $3^m$ is odd, $A_p+3^m z$ runs through every residue.
With $D=A_q-A_p$ and $E=B_q-B_p$ this forces

$$
H(x+D)\equiv H(x)+E\pmod{2^h}\quad\text{for every }x.
$$

**Step 3. Test just two mergers.** The source has the identities

$$
T_3(1)=T_3(4)=2,\qquad
T_3(1+2D)=T_3(4+6D)=2+3D.
$$

The target must preserve both mergers modulo $2^{h-1}$. Its inputs
have moved by $2E$ and $6E$. If parity is preserved, their images
move by $5E$ and $3E$. If parity is reversed, the moves are $E$ and
$15E$. Therefore $2^{h-1}$ divides either $2E$ or $14E$. Both give
$2^{h-2}\mid E$. Low-bit agreement in both directions forces
$2^{h-2}\mid D$, impossible since $0<D<3^m\le2^{h-2}$.

So the $2^m$ tables are distinct. Any two prefixes leaving the same
memory state must give identical tables. The [formal lower bound](../lean/CollatzRecodingCost.lean)
even allows arbitrary functions for storing the prefix and answering
the remaining block. It imposes no time or program-size bound on
either function.

## General classification on streams

[Lean checks the classification](../lean/CollatzMultiplierClassification.lean)
using compatible finite residues. A stream is a compatible sequence of
residues at all binary widths, equivalently a 2-adic integer. All choices
of the positive odd multiplier and odd constant have the two possible
parity orientations by the same inversion argument.

**Equal multipliers.** For $T_{a,c}$ and $T_{a,d}$ use $H(x)=dx/c$.
Division by odd $c$ exists on streams. The identity $cH(x)=dx$
immediately gives the clock equation and preservation of parity.
After reading $i$ bits let $x_i,y_i$ be the low input and output words,
and save the signed carry $r=(d x_i-c y_i)/2^i$. Initially $r=0$.
On input bit $u$, choose the unique bit $v$ making $r+du-cv$ even.
The next carry is $(r+du-cv)/2$. Its magnitude stays at most
$|c|+|d|$, giving a finite device. The inverse interchanges $c,d$.

**Different multipliers.** Scaling by the constants at each end
reduces the question to $T_a,T_b$ with constants 1. The endpoint
argument needs $a\ge3$ to distinguish 1 and 2 modulo $a$. For $a=1<b$,
apply it to the inverse. The inverse of a reversible letter-to-letter device is
finite-state too, since after each reachable prefix the two next
output bits form a permutation. As above the choices OE and EO have
distinct endpoints modulo $a^m$. The last pair satisfies
$4A=au+1$ or $4A=au+2$, so one can peel pairs modulo successive powers
of $a$. The bound $A<a^m$ follows by adding one high input bit at a
time. If the previous endpoint is below $a^s$, the extra bit makes it
less than $2a^s$ before the next tick. The even branch then gives a
value below $a^s$ and the odd branch gives a value below $a^{s+1}$.

A collision of tables again implies a translation. Replace $1,4$ by
$1,a+1$, and move those inputs by $2D,2aD$. The same merger now
forces

$$
2^{h-1}\mid (b-a)E\quad\text{or}\quad
2^{h-1}\mid (1-ab)E.
$$

Both coefficients are nonzero. Choose $h$ so that
$2^{h-1-v}\ge a^m$, where $v$ is the greater of the numbers of factors
of two in the two coefficients. This rules out a collision. A fixed
number of states cannot accommodate $2^m$ choices for every $m$.
For equal $a=b\ge3$, the second coefficient alone also rules out a
finite-state parity reversal.

**Uniformity and cost.** [The formal proof](../lean/CollatzMultiplierClassification.lean)
distinguishes three claims for any signed odd constants $c,d$.

* `at_width` gives a machine for each prescribed $N$, using a
  [finite tree of prefixes](../lean/CollatzMultiplierTrie.lean) between the two scalings.
* `bounded_designs` says that a common state budget for all $N$ exists
  exactly when $a=b$, even if the transition table may change with $N$.
* `classification` proves the same equivalence for one machine doing all widths.

For $a\ne b$, let $B(t)=2|t|+3$. At width
$N=(2+a+b)m+ab+1$, `signed_cost` proves that every such machine
with $q$ states satisfies $B(c)qB(d)\ge 2^m$. Each factor $B$ pays
for a normalization machine. This convenient symmetric bound leaves
slack. When $a\ge3$, `cost_at` gives the same inequality at
$N=2m+n+v+1$ if $a^m\le2^n$ and both coefficients above are nonzero
modulo $2^{v+1}$. For constants 1 the [direct bound](../lean/CollatzMultiplierBound.lean)
needs neither factor. The bits of memory required grow linearly with
width for fixed unequal multipliers. The count of states grows exponentially.

**What changes on positive integers?** The following deduction is on paper.
For $a=b\ge3$, parity preservation
therefore forces the unique map $x\mapsto dx/c$. If it must also take
the positive integers onto the positive integers, the ratio must be
1, by considering the image and preimage of 1. For example, negation
is a two-state stream translator to $3x-1$, but sends positive inputs
to negative ones. It carries the positive cycle $5,7,10$ of $3x-1$
to the negative cycle $-5,-7,-10$ of $3x+1$. Dropping the input
condition loses precisely this distinction.

## Stress tests and scope

The entries count distinct remaining tables over **all** prefixes.
Each row uses $k=2m$ and $h=2m+2$. “Flip” means complement every
parity in the orbit. The shift is ordinary halving with rounding down.

| Total bits | $3\to5$ preserve | $3\to5$ flip | Identity | Negation to $3x-1$ | Parity code to shift | $3\to3$ flip |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 3 | 4 | 1 | 2 | 4 | 4 |
| 10 | 16 | 16 | 1 | 2 | 12 | 16 |
| 14 | 61 | 64 | 1 | 2 | 38 | 64 |
| 18 | 241 | 256 | 1 | 2 | 127 | 256 |

The identity and the last column describe the same dynamics. That is
why a comparison needs the **cheapest** allowed translator. The proof
for 3 and 5 rules out cheap choices in both orientations. The result
also explains a limit of the [earlier prefix counts](prefix-control.md).
Matching counts for two machines leave open whether the individual
prefixes can be matched at low cost.

Two more controls come from the [independent parity-word enumeration](../claude/review/checks/recoding_cost_nulls.py).
Both preserve parity, with $3x+1$ as the source.

| Target odd rule before halving | 6 bits | 10 bits | 14 bits | 18 bits |
|---|---:|---:|---:|---:|
| $x+1$ | 4 | 12 | 38 | 127 |
| $3x+5$ | 4 | 5 | 5 | 5 |

The first target takes $x$ to $\lceil x/2\rceil$, so every positive
input reaches 1. The second admits a five-state translator by multiplication
by 5, whose carry ranges from 0 to 4. It has the positive cycle
$19\to31\to49\to76\to38\to19$. This cycle lies outside the image of
positive integers under the translator, since none of its terms is a
multiple of 5.

A short recursive specification can require growing memory to execute.
The argument lets the high data vary across all possible continuations.
It supplies no lower bound on the length of a proof, no comparison with
an unrestricted Turing machine and no conclusion about the eventual
behavior of a single positive orbit.

## What memory misses about rational inputs

A rational number with odd denominator has an eventually periodic
binary stream, and conversely. A finite-state translator preserves
eventual periodicity because the state and the input phase eventually
repeat together. For the parity-reversing self-map $\Omega$ of $T_3$,
[Monks and Yazinski, Theorem 2.1](https://monks.scranton.edu/files/pubs/AutoConjV13.pdf)
prove that $\Omega$ sends every positive integer to a rational number
if and only if there is no divergent positive orbit. Other positive
cycles would still have to be excluded.

One can already rule out a fixed finite-state implementation of $\Omega$
from [Edgington, Theorem 1](https://arxiv.org/pdf/1206.0553#page=3).
The identity $1+\Omega(2^j x)=(2/3)^j(1+\Omega(x))$ makes the first
$j$ output bits all ones after $j$ input zeros. Removing them leaves
the function $x\mapsto 3^{-j}(1+\Omega(x))-1$. These functions differ
as $j$ varies. This compares different depths. Our lower bound separates
many prefixes at a **single** depth.

Even knowing all table counts cannot determine rationality preservation
for general binary isometries. Consider $F(x)=x+2x^2$. The difference
$F(x)-F(y)$ is $x-y$ times an odd factor, so $F$ permutes each width.
Its remaining table after reading $k$ bits $p$ is

$$
\left\lfloor F(p)/2^k\right\rfloor+(1+4p)z+2^{k+1}z^2\pmod{2^h}.
$$

At $h=k+2$, subtracting column 0 from column 1 recovers $p$, so all
$2^k$ tables differ. At **every** cut the inverse has the same count,
since its tables are the inverse permutations in a different order.
Yet $F$ takes rationals to rationals, while $F^{-1}(2)$ is irrational
because $2x^2+x-2=0$ has discriminant 17. This example imposes no
Collatz clock. It explains why a general inference from memory cost
alone would fail.

## Prior work and reproduction

The closest precedent I found is [Grigorchuk and Šunić, *Conjugates of the
shift map and self-similar groups*, p. 50](https://gavrylkiv.cnu.edu.ua/wp-content/uploads/sites/188/2025/07/xv_uac_abstracts.pdf#page=50).
Their 2025 conference abstract announces exponential growth of the Moore
diagram of the minimal automaton for the Terras parity map from $T_{3,1}$
to the shift $T_{1,-1}$. We make no claim of priority for this growth.
The abstract does not specify the number of additional bits needed to
distinguish the states or compare two distinct multipliers greater than one.
Knowing that two parity maps separately require many states does not settle
the cost of their composition with one inverted. The maps can cancel,
as in $Q_a^{-1}Q_a$. The merger argument tests the composite itself.

[Bernstein and Lagarias](https://websites.umich.edu/~lagarias/doc/bernstein.pdf)
develop the 2-adic conjugacy and its finite permutations.
[Monks and Yazinski](https://monks.scranton.edu/files/pubs/AutoConjV13.pdf)
describe the parity-complementing self-conjugacy.
[Kraft and Monks, §1](https://monks.scranton.edu/files/pubs/KraftMonks.pdf)
place it in the wider class of continuous maps commuting with the shift.
[Edgington, Sections 2–3](https://arxiv.org/pdf/1206.0553) treats
general odd multipliers and constants, including the scaling identity.
[Anashin, Section 4](https://arxiv.org/pdf/1112.5089) gives a general
criterion for finite-state 2-adic functions. The question here is the
number of distinguishable continuations at a specified finite cut in
a direct translation between two shortcut rules. No priority claim.

[Dhiman and Pandey, Theorem 8](https://arxiv.org/pdf/2601.12772v2#page=4)
study a related automata question. For an odd prime $q$ and odd $d$,
they prove that the relation $z=T_{q,d}^k(x)$ with $P=2^k$ on positive
triples $(x,z,P)$ is undefinable in base-2 Büchi arithmetic. They extract
powers of $q$ from differences between two lifted trajectories. Here
the one-step mergers constrain a translation between two rules, even
when the multipliers are powers of the same integer, as with 3 and 9.

The [audit](../experiments/CollatzMultiplierAudit.py) builds the classification
and the 3-to-5 specialization in an empty directory and checks the
axioms of the listed results. The [finite tests](../experiments/CollatzRecodingChecks.py)
and [independent counts](../claude/review/checks/recoding_cost_nulls.py)
reproduce the tables. Run from the repository root with Lean 4.29.0
and Python 3.

~~~sh
python3 -B experiments/CollatzMultiplierAudit.py
python3 -B experiments/CollatzRecodingChecks.py
python3 -B claude/review/checks/recoding_cost_nulls.py
~~~

To rebuild the [paper](../paper/finite-state-conjugacy.tex) with its merger diagram,
install Tectonic and Python's ReportLab and run
`python3 -B paper/build-recoding-paper.py` from the repository root.
