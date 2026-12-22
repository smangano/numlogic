# The 24 three-state machines as integer recurrences

20 December 2026 · [Original census](small-machine-families.md) · [Data](../results/small-machine-arithmetic.json) · [Wolfram Language](../notebooks/SmallMachineArithmetic.wl) · [Generator and checks](../experiments/SmallMachineArithmetic.py)

**All 24 maps are distinct as functions.** The eight values
$F(0),\ldots,F(7)$ distinguish them all. Inputs through 6 leave one tie.
Machines 13814 and 13820 both begin $1,0,3,5,11,10,7$, then give 1 and
3 respectively.

There are **19 different sets of possible outputs**. Five machines can
produce every nonnegative integer. Two others, 13815 and 40374, produce
the same proper subset. **17169 is the only one whose outputs share a
factor greater than one.** Its output gcd is 3.

This is a classification of **one application** of each map on
$\mathbb N=\{0,1,2,\ldots\}$. The machines read binary integers with a
zero tail. They have no fixed word width or prescribed extension to
negative inputs. The [existing reductions](../lean/SmallMachineFamilies.lean)
explain why these 24 representatives sufficed for the 39 tables under
study. A subsequent [Lean proof for 17169](https://github.com/smangano/numlogic/blob/9bd8007/notes/17169-weighted.md)
establishes eventual repetition for every input of 17169, 5022 and 28935.
The [zero-run proof](321-zero-runs.md) does the same for 321, 19278 and 28922.
The [strict contraction proof](25902-28350-zero-runs.md) gives the fixed
points and entry times for 25902, 10257, 13377 and 28350.
The [position-weighted proof](17262-zero-positions.md) settles 17262,
13173 and 25803. The [alternating-tail and tile proofs](three-table-arguments.md)
settle 9450, 14252, 10134, 2469 and 14235. The [state prices](23649-state-price.md)
settle 11502, 23649 and 28940, and the [two-zero proof](run-readings.md)
settles 13820. The [return invariant](40554-return.md) settles 40554.
The [two-tick price](315-independent.md) settles 315 and transfers
eventual repetition to 28706. The catalogue keeps the original roster
for comparison.

## How to read a row

Choose a machine and use its base values for 0 and 1. For $x\ge2$ write
$x=4n+r$ with $0\le r<4$. Each entry in the last four columns gives
$F(x)$ in terms of the **same** function on smaller integers. The
abbreviations below stand for expressions evaluated only when used.

$$
p=n\bmod 2,\qquad A=2F(2n),\qquad B=2F(2n+1),\qquad D=4F(n).
$$

Three rows also use $K_c(n)$. Its odd branch has $2n-1\ge1$.

$$
K_c(n)=
\begin{cases}
4F(n)+4-c & n\text{ even},\\
2F(2n-1)+c & n\text{ odd}.
\end{cases}
$$

For example, **17169** has base $(0,3)$. It returns $2F(2n)$ for
remainders 0 and 3, and $4F(n)+3$ for remainders 1 and 2. So
$F(13)=4F(3)+3=4(2F(0))+3=3$. The [earlier case study](17169-prior-art.md)
derives the same rule directly.

The six-digit key identifies the scan up to state renaming, ignoring
which state is chosen to start. The decimal code fixes the whole machine.
In the table $K_c$ means $K_c(n)$.

| Code | Scan key | $(F(0),F(1))$ | $F(4n)$ | $F(4n+1)$ | $F(4n+2)$ | $F(4n+3)$ |
|---:|:---:|:---:|:---:|:---:|:---:|:---:|
| 1494 | `035010` | $(0,3)$ | $A$ | $4F(n-p)+3-2p$ | $B+1$ | $A$ |
| 40374 | `035015` | $(0,3)$ | $A$ | $K_1$ | $B+1$ | $A$ |
| 40338 | `034015` | $(0,2)$ | $A$ | $K_2$ | $B+1$ | $A$ |
| 9450 | `034111` | $(0,2)$ | $A$ | $4F(n-p)+2$ | $B+1$ | $A+1$ |
| 40554 | `034115` | $(0,2)$ | $A$ | $K_2$ | $B+1$ | $A+1$ |
| 17262 | `035112` | $(0,3)$ | $A$ | $D+3-2p$ | $B+1$ | $A+1$ |
| 17169 | `031530` | $(0,3)$ | $A$ | $D+3$ | $D+3$ | $A$ |
| 23643 | `031421` | $(0,2)$ | $A$ | $D+2-2p$ | $D+3-2p$ | $A+1$ |
| 23649 | `031521` | $(0,2)$ | $A$ | $D+2$ | $D+3$ | $A+1$ |
| 315 | `031422` | $(0,2)$ | $A$ | $D+2-2p$ | $D+3-2p$ | $D+2-2p$ |
| 321 | `031522` | $(0,2)$ | $A$ | $D+2$ | $D+3$ | $D+2$ |
| 1611 | `031432` | $(0,3)$ | $A$ | $D+3-2p$ | $D+3-2p$ | $D+2-2p$ |
| 10134 | `035411` | $(0,3)$ | $A$ | $4F(n-p)+3$ | $B+1$ | $4F(n-p)+2$ |
| 25902 | `035513` | $(0,3)$ | $A$ | $D+3$ | $B+1$ | $D+3$ |
| 28724 | `031421` | $(1,0)$ | $B+1$ | $B$ | $D+2p$ | $A+1$ |
| 11286 | `031421` | $(0,1)$ | $A$ | $A+1$ | $B+1$ | $4F(n+1-2p)+2p$ |
| 20358 | `031432` | $(0,1)$ | $A$ | $A+1$ | $B+1$ | $4F(n+1-p)+2-2p$ |
| 28350 | `031533` | $(0,1)$ | $A$ | $A+1$ | $B+1$ | $4F(n+1-p)+3$ |
| 13814 | `034015` | $(1,0)$ | $B+1$ | $B$ | $A+1$ | $D+1$ |
| 13815 | `035015` | $(1,0)$ | $B+1$ | $B$ | $A+1$ | $D+3-2p$ |
| 13820 | `034115` | $(1,0)$ | $B+1$ | $B$ | $A+1$ | $D+1+2p$ |
| 14031 | `035010` | $(1,0)$ | $B+1$ | $B$ | $B$ | $D+3-2p$ |
| 14247 | `035011` | $(1,0)$ | $B+1$ | $B$ | $B+1$ | $D+3-2p$ |
| 14252 | `034111` | $(1,0)$ | $B+1$ | $B$ | $B+1$ | $D+1+2p$ |

## What the arithmetic reveals

**Five rows use just $A,B,D$ and constants.** These are 321, 13814,
17169, 23649 and 25902. Sixteen more use the parity of $n$ explicitly.
The remaining three use $K_c$. This grouping describes the displayed formulas.
There may be other ways to shorten them.

**A single branch can change the entire range.** Compare 1494 and
40374. They have identical bases and identical right-hand sides on seven
residues modulo 8, after substituting each machine's own $F$. On the eighth,

$$
\begin{aligned}
F_{1494}(8u+5)&=4F_{1494}(2u)+1,\\
F_{40374}(8u+5)&=2F_{40374}(4u+1)+1.
\end{aligned}
$$

At input 5 these give 1 and 7. Machine 1494 is onto, while 40374 can
never produce 6. Even inputs selecting the same formula may have
different values once a recursive call reaches the changed branch.
For example, at 10 both use $2F(5)+1$, giving 3 and 15.

**The extra recursion in $K_c$ has a simple arithmetic meaning.** For
40338, 40374 and 40554, let $G(n)=F(4n+1)$. Then
$G(2v)=4F(2v)+4-c$ and $G(2v+1)=2G(v)+c$. Every trailing one of $n$
doubles $G+c$ in the reconstruction. Writing $n+1=2^t(2v+1)$ gives

$$
F(4n+1)=2^{t+2}\big(F(2v)+1\big)-c.
$$

For instance, $n=3$ has two trailing ones, so $F_{40374}(13)=16-1=15$.
This recursion happens inside a single tick. It gives no decrease
guarantee for successive ticks.

## Exactly which outputs occur?

For 17169 every maximal run of binary ones must have even length.
For 28350 the same condition holds **except** that the run at the units
end may have either length. Thus $7=111_2$ is possible for 28350 and
impossible for 17169, while $14=1110_2$ is impossible for both.

For 13815 and 40374, exclude a maximal run of **exactly two** ones
followed by a zero. For 14247, exclude a run of length **2 modulo 3**
followed by a zero. All three exclude $6=110_2$. They first disagree at
$62=111110_2$, accepted by the first two alone. The first two already
differ as functions at zero, with values 1 and 0.
For 14247 the [constructive image proof](../lean/SmallMachine14247Image.lean)
also finds a predecessor for every output that passes.

Here is a complete arithmetic membership test for every row. The strings
are short lists of digits indexed from **zero**. Start with $R(0)=0$.
For $2u+b>0$ set $R(2u+b)$ to digit $R(u)$ of column $T_b$. Then $y$
is possible exactly when digit $R(y)$ of the last column is 1.
Equivalently, read the bits of $y$ from left to right, starting at
state 0. The test also works with leading zeros.

| Code(s) | Least missing output | $T_0$ | $T_1$ | Accept |
|---|---:|:---:|:---:|:---:|
| 315 | 1 | `0213` | `1033` | `1010` |
| 321 | 1 | `0233` | `1013` | `1010` |
| 1494, 11286, 14031, 23643, 28724 | none | `0` | `0` | `1` |
| 1611 | 1 | `0215436` | `1341466` | `1011011` |
| 9450 | 4 | `0233` | `1003` | `1110` |
| 10134 | 1 | `0233` | `1203` | `1010` |
| 13814 | 6 | `00344` | `12214` | `11100` |
| 13815, 40374 | 6 | `00330` | `12434` | `11101` |
| 13820 | 2 | `0245405` | `1301466` | `1101011` |
| 14247 | 6 | `0033` | `1203` | `1110` |
| 14252 | 2 | `0233` | `1003` | `1100` |
| 17169 | 1 | `022` | `102` | `100` |
| 17262 | 2 | `024042` | `135340` | `110101` |
| 20358 | 2 | `0215436` | `1341466` | `1101011` |
| 23649 | 4 | `024042` | `135340` | `111100` |
| 25902 | 1 | `0222020` | `1324566` | `1001111` |
| 28350 | 2 | `022` | `102` | `110` |
| 40338 | 3 | `00344` | `12214` | `11010` |
| 40554 | 4 | `0245405` | `1301466` | `1111011` |

For example, use row 40374 on 6. Reading 110 takes the state through
$0\to1\to2\to3$, whose acceptance digit is 0. This proves the exclusion
for every input once the construction below is established.

All 19 rows give different answers already on $0\le y<64$. Conversely,
machines sharing a row agree on **every** target because their tests
are identical. The gcd is computed by taking the gcd $g$ of attainable
values through 255, then carrying $y\bmod g$ alongside the membership
test. Every reachable accepting state has remainder zero. Together the
finite witnesses and this divisibility check prove equality.

## Where the rules come from

### Replacing the three states by a single integer function

[The decoder](../lean/SmallMachineSlow.lean#L17-L58) takes digit
$2q+b$ of the decimal code written in base six, numbering from the
units end. Quotient and remainder on division of this digit by two give
the next state and output bit. State 0 starts the tick. The first output
bit is discarded. Subsequent output bits, including those produced by
the zero tail, are retained.

Let $S_q(n)$ be the entire output from state $q$, without discarding
a bit. Its value at zero is the output of the first two zero wires.
The checker verifies $S_q(0)=o+2S_{q'}(0)$ for each zero transition
$q\to q'$ emitting $o$. Iterating this identity verifies the padding
convention to arbitrary length. For both input bits we therefore have

$$
S_q(2n+b)=o+2S_{q'}(n),\qquad F(2n+b)=S_{\delta(0,b)}(n),
$$

where the first equation uses the transition from $q$ on $b$, and
$\delta(0,b)$ is the next state from the start.

Read exactly $k\ge1$ low bits encoding $r$, leaving state $q$ and
retained low output $h$. Now $F(2^k n+r)=h+2^{k-1} S_q(n)$.
If a shorter nonempty prefix of $d$ bits encoding $s$ reaches the same
state with retained output $j$, elimination gives

$$
F(2^k n+r)=2^{k-d}F(2^d n+s)+h-2^{k-d}j.
$$

In all 24 tables each state has such an address of length one or two.
Use the shortest address, breaking ties by least retained output then
least input. Start with two input bits. If the address is equally long,
read one more bit and use the address of the state reached then.
In each resulting branch the argument on the right is smaller for
$x\ge2$. The checker tests the smallest allowed $n$ and compares the
slopes, which proves the inequality for all larger $n$.

For example, $8u+5$ begins with bits $1,0,1$ in scan order. In both
1494 and 40374 the first two bits take the state from 0 to 1 to 2,
leaving one retained bit equal to 1. The third bit makes the difference.

* **1494** emits 0 and returns to state 0, also reached by the single
  bit 0. Thus $h=1$, $j=0$ and the answer is $4F(2u)+1$.
* **40374** emits 1 and stays at state 2, reached already after the
  first two bits. Thus $h=3$, $j=1$ and the answer is
  $2F(4u+1)+3-2=2F(4u+1)+1$.

Before combining expressions, the third bit is read on just six
different sets of remainders $r$ modulo 4. This describes the construction,
even where parity disappears after simplification.

| Remainders split | Codes |
|---|---|
| 1 | 1494, 9450, 17262, 40338, 40374, 40554 |
| 1, 2 | 17169, 23643, 23649 |
| 1, 2, 3 | 315, 321, 1611 |
| 1, 3 | 10134, 25902 |
| 2 | 28724 |
| 3 | 11286, 13814, 13815, 13820, 14031, 14247, 14252, 20358, 28350 |

### Testing the range without a search cutoff

Let $Q(y)$ be the states $q$ for which some nonnegative integer $z$
has $S_q(z)=y$. For a set of states $U$, let $P_b(U)$ contain each state
that has **some** transition emitting $b$ and ending in $U$. Then

$$
Q(2y+b)=P_b(Q(y)).
$$

The base case needs care. Begin with the states for which $S_q(0)=0$.
Repeatedly add $P_0$ of the current set until nothing changes. A state
added this way can emit only zeros by following a finite path to a
state with silent zero tail. Conversely every finite input eventually
runs out of nonzero bits, so every witness to membership in $Q(0)$
has such a path. For instance, in 17169 state 2 emits the integer 3
on zero input. Reading a single 1 instead emits 0 and enters state 1,
which is silent on zeros. Thus $2\in Q(0)$ even though $S_2(0)=3$.

Starting at $Q(0)$, read the output from its most significant bit.
Accept if the final set meets the two possible states after the
discarded wire. There are at most eight subsets of three states.
The generator merges states with identical future acceptance behavior
by refining the partition into accepting and rejecting states.

As a separate check, to witness an output below $2^k$, allow one
discarded wire, $k$ output wires and at most two extra input wires.
A shortest all-zero-output path to a silent state cannot repeat a
state. Thus checking all inputs below $2^{k+3}$ suffices **for these
$k$-bit targets**. This independently checks the range calculation on
small outputs.

### Context and limits

These are applications of standard digit recurrences and projection of
regular relations. For example, the vector of the three $S_q(n)$,
$F(n)$ and a constant 1 has fixed linear updates under $n\mapsto 2n+b$.
See [Allouche and Shallit, Theorem 2.2(d–e)](https://cs.uwaterloo.ca/~shallit/Papers/as0.pdf#page=3)
and [Khoussainov and Minnes, p. 10](https://arxiv.org/pdf/0809.3430#page=10).
The latter explains why eliminating the input preserves recognition
by a finite automaton. The state and tail calculations above specify
how it works in this census. Only [17169](17169-prior-art.md) has had
the separate case-specific literature review in this series.
No claim of originality or community-wide open status follows.

## Using the catalogue

From the repository root in Wolfram Language run

~~~wolfram
Get["notebooks/SmallMachineArithmetic.wl"]
MachineCodes[]
MachineRules[40374]
MachineValue[40374, 13]                      (* 15 *)
MachineOutputQ[40374, 6]                     (* False *)
Select[MachineCodes[], MachineOutputQ[#, 6] &]
NestList[MachineValue[17169, #] &, 15, 5]   (* {15, 30, 27, 60, 54, 15} *)
~~~

In the [JSON file](../results/small-machine-arithmetic.json) each record
contains the code, scan key, base pair, rules, image test, first missing
output (null for an onto map) and gcd. A rule $[m,r,a,b,p,d]$ means
$F(mn+r)=pF(an+b)+d$ for $mn+r\ge2$. Here $p$ is the multiplier in
the raw rule. Each image row is $[\text{accept},T_0,T_1]$ for one state.
The readable table above combines pairs of raw rules by substituting
$n=2u$ or $n=2u+1$.

~~~sh
python3 -B experiments/SmallMachineArithmetic.py
WolframKernel -noinit -script notebooks/tests/SmallMachineArithmetic.wls
~~~

The Python command (3.9 or later) regenerates the data in memory, checks
the committed file and both printed tables, then reports the results of
testing 4,096 inputs and 256 output queries per machine against
[the census simulator](../claude/machines/show.py). Add
`--write` to replace the file. The [Wolfram tests](../notebooks/tests/SmallMachineArithmetic.wls)
decode the base-six tables separately, checking 514 inputs and 64 image
queries per table, a long input and a known cycle. These checks accompany
the written derivations. The new catalogue has no Lean certification.
