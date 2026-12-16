# The memory cost of translating one Collatz machine into another

Can the same small device translate between two machines at every
binary width? We ask the device to read from the low end, write one
output bit per input bit, and translate one tick into one tick. The
output already written is unavailable as working storage.

**Lean-checked result.** Take the shortcut rules $3x+1$ and $5x+1$.
At width $4m+2$, every such reversible translator must retain at least
$m$ bits after reading the first $2m$ bits. This holds even when the
designer knows the width and builds a different device for each width.
Storing the entire input prefix gives the elementary upper bound of
$2m$ bits at that cut. Thus the minimum memory there grows linearly.

**Paper result.** For the whole family with positive odd multiplier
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
[existence and uniqueness for each orientation](../CollatzRecodingExists.lean).
The memory bound concerns executing the translation in one pass.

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

The [endpoint bound](../CollatzDigitEnvelope.lean) comes from the
low-word restriction. To see why the $A_p$ are distinct, write $u$
for the value just before the last pair. For OE, $4A_p=3u+1$.
For EO, $4A_p=3u+2$. Reduction modulo three reveals the last choice.
Recover $u$, then reduce it modulo $3^{m-1}$ to discard the effect
of the last two input bits. The same reasoning recovers the earlier
choices. [Lean construction](../CollatzRecodingWitness.lean)

**Step 2. A collision in memory would force a translation symmetry.**
Use $h=n+2$ unread bits with $2^n\ge3^m$. The convenient choice $n=2m$
gives the stated width. Define the table after prefix $p$ by

$$
R_p(z)=\left\lfloor H(p+2^kz)/2^k\right\rfloor\bmod 2^h .
$$

The target also sees $m$ odd ticks, even if every parity is reversed.
For some constant $B_p$ the [translated equation](../CollatzRecodingLift.lean)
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
memory state must give identical tables. The [formal lower bound](../CollatzRecodingCost.lean)
even allows arbitrary functions for storing the prefix and answering
the remaining block. It imposes no time or program-size bound on
either function.

## General classification on streams

This section is a paper argument. A stream is a compatible sequence of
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
reduces the question to $T_a,T_b$ with constants 1. Invert if needed
so $a\ge3$. The inverse of a reversible letter-to-letter device is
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

**What changes on positive integers?** For $a=b\ge3$, parity preservation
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

A short recursive specification can require growing memory to execute.
The argument lets the high data vary across all possible continuations.
It supplies no lower bound on the length of a proof, no comparison with
an unrestricted Turing machine and no conclusion about the eventual
behavior of a single positive orbit.

## Prior work and reproduction

[Bernstein and Lagarias](https://websites.umich.edu/~lagarias/doc/bernstein.pdf)
develop the 2-adic conjugacy and its finite permutations.
[Monks and Yazinski](https://monks.scranton.edu/files/pubs/AutoConjV13.pdf)
describe the parity-complementing self-conjugacy.
[Edgington, Sections 2–3](https://arxiv.org/pdf/1206.0553) treats
general odd multipliers and constants, including the scaling identity.
[Anashin, Section 4](https://arxiv.org/pdf/1112.5089) gives a general
criterion for finite-state 2-adic functions. The question here is the
number of distinguishable continuations at a specified finite cut in
a direct translation between two shortcut rules. No priority claim.

Run the following from the repository root with Lean 4.29.0 and Python 3.
The [test](../CollatzRecodingChecks.py) enumerates all inputs at the four
displayed widths and checks the clock and low-bit conditions. The Lean
files prove the 3-to-5 results for arbitrary widths satisfying the bounds.

~~~sh
set -eu
export LEAN_PATH="$(mktemp -d /tmp/numlogic-recode.XXXXXX)"
for module in CollatzDescent CollatzRunDescent CollatzDigitEnvelope CollatzRecodingWitness CollatzRecodingLift CollatzRecodingCost CollatzRecodingExists
do
  lean -o "$LEAN_PATH/$module.olean" "$module.lean"
done
cat > "$LEAN_PATH/Audit.lean" <<'LEAN'
import CollatzRecodingExists
open BooleanMachine
#print axioms recoding_witness
#print axioms recoding_lift
#print axioms recoding_translation
#print axioms recoding_separates
#print axioms recoding_memory
#print axioms recoding_bits
#print axioms recoding_exists
#print axioms recoding_unique
LEAN
lean "$LEAN_PATH/Audit.lean"
python3 -B CollatzRecodingChecks.py
~~~
