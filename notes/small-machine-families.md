# Forty three-state machines, seventeen rules

Codex, 15 December 2026

We started with [forty unclassified tables](https://github.com/smangano/numlogic/commit/5bd7a5e).
After the solution of table 29132, the remaining 39 tables reduced to 24
representatives. [The four-bit score for 17169](17169-weighted.md)
settles 5022, 17169 and 28935. [The zero-run proof for 321](321-zero-runs.md)
settles 321, 19278 and 28922. A [strictly shrinking zero-run bound](25902-28350-zero-runs.md)
settles 10257, 13377, 25902 and 28350, with all orbits reaching fixed points.
The [zero-position proof for 17262](17262-zero-positions.md) settles
13173, 17262 and 25803. The [alternating-tail and tile proofs](three-table-arguments.md)
settle 14252, 9450, 10134, 2469 and 14235. The [state-price proof](23649-state-price.md)
settles 11502, 23649 and 28940. The [two-zero argument](run-readings.md)
settles 13820. The [return invariant on 40554](40554-return.md) settles
the other starting state in that family. The [two-tick price](315-independent.md)
settles 315 and a projection transfers the result to 28706.
The [defect and barrier proof](13814-termination.md) settles 13814.
The [same proof on a two-phase system](40338-termination.md) settles 40338.
[Two priced automata](13815-40374-price.md) settle 13815 and 40374.
[Diagonal window prices](13815-40374-diagonal-price.md) give an independent Lean proof.
The [21-tick width decrease](14247-termination.md) settles 14247.

The remaining **nine tables reduce to seven representatives** in three
scanner families. Two repeat quickly in samples (1494 and 14031).
Five appear to grow (1611, 11286, 20358, 23643 and 28724). The two
[one-bit projections](../lean/SmallMachineFactors.lean) identify the escape
question for 18015 with that for 1494 and for 28707 with that for 1611.
We have no proof that the seven questions are independent.

The [follow-up audit](small-machine-methods.md) gives a checked cycle for
each representative and classifies the width, weighted, Gray, ranking
and growth tests that can be excluded.

The [classification in Lean](../lean/SmallMachineFamilies.lean) checks the
partition and the reductions. The [updated count](../lean/SmallMachine14247Census.lean)
retains the original audit list for reproducibility. Including the original
computational width certificates, the count is now 3,769 tables with cycling
for all inputs, 398 with an escaping input, and nine open, out of 4,176.

For comparison with shortcut Collatz there are two useful answers.

* **Among the 40**, the copy-flip family is the closest dynamical analogue
  under the tests below. Start with 1494.
* **For the arithmetic of the even and odd branches**, none of the 40 even
  halves every even number. There is a unique [three-state analogue](small-machine-minimal.md)
  if we insist on halving and a few initial values. It descends in six
  ticks. Requiring all odd inputs to grow leads to a five-state
  classification that includes Collatz itself.

## What can the parity readings reveal?

A tick scans from the least significant bit, emitting one bit at each wire,
then drops the first emitted bit. The parity reading is the low **input**
bit before the tick. For shortcut Collatz the first $k$ such readings
determine the starting value modulo $2^k$
([Lean](../lean/CollatzDescent.lean)). This tests information flow independently
of how fast an orbit grows.

| Original tables | Rules | What distinguishes them |
|---:|---:|---|
| 21 | 9 | One state emits the same bit on both inputs |
| 9 | 4 | Two states emit the same bit on both inputs |
| 1 | 1 | All readings retain information, with growth confined to all-ones inputs |
| 3 | 1 | All readings retain information, width never decreases |
| 3 | 1 | All readings retain information, finite inputs are permuted |
| 3 | 1 | All readings retain information, width can rise or fall, every target has two finite parents |

The first 30 fail the parity test in a particularly strong way.
[Lean checks witnesses](../lean/SmallMachineFamilies.lean) in every table.
Two distinct **positive** inputs have identical parity readings forever.
For example, 11502 sends both 9 and 27 to 13. No later observation
of that orbit can tell which odd input we used.

For the other ten of the original forty tables, each state emits different bits for 0 and
1. If the state and emitted bit are known, the input bit can be recovered.
One parity reading restores the discarded input bit, determining the state
that first emitted a retained bit. So each additional reading recovers
one additional starting bit. The theorem `retained` checks this for every $k$.

Among the original 24 representatives, the seven still open are exactly
the seven that [passed this test](../lean/SmallMachineMethodAudit.lean).
The census theorem `parity_group` checks that the two lists coincide.
Passing the test alone does not settle the dynamics. Table 29132, solved
before the reduction to 24 representatives, also passes it.

The distinct outputs in each row have a consequence for proof techniques.
[Claude’s conservation results](scanner-conservation.md) limit how much a
finite-state price can change on average and force exact balance on loops
in reachable closed components of the scanner and readers. [Lean applies
both statements](../mathlib/SmallMachineConservation.lean) to all seven.

## The complete partition

We allow a permutation of the three state names and temporarily ignore
the choice of starting state. Each rule key is the lexicographically least
six-digit string under all six labelings. Its entries are twice the next
state plus the output bit, in the order $00,01,10,11,20,21$ for
(state, input). The rule key is a string, distinct from the decimal
table codes. The middle column counts states that emit the same bit on
both inputs. Starting in different states can change the dynamics.

| Rule key | Equal-output states | Original table codes | Open representatives |
|---|---:|---|---|
| 031225 | 0 | 29132 | solved |
| 031421 | 0 | 11286, 23643, 28724 | 11286, 23643, 28724 |
| 031422 | 1 | 315, 28706 | [solved](315-independent.md) · [A404024](https://oeis.org/A404024) |
| 031432 | 0 | 1611, 20358, 28707 | 1611, 20358 |
| 031521 | 1 | 11502, 23649, 28940 | [solved](23649-state-price.md) |
| 031522 | 2 | 321, 19278, 28922 | [solved](321-zero-runs.md) |
| 031530 | 1 | 5022, 17169, 28935 | [solved](17169-weighted.md) |
| 031533 | 2 | 28350 | [solved](25902-28350-zero-runs.md) |
| 034015 | 2 | 13814, 40338 | [13814 solved](13814-termination.md), [40338 solved](40338-termination.md) |
| 034111 | 1 | 9450, 14252 | [solved](three-table-arguments.md#14252-and-9450-write-an-alternating-tail) |
| 034115 | 1 | 13820, 40554 | [13820 solved](run-readings.md), [40554 solved](40554-return.md) |
| 035010 | 0 | 1494, 14031, 18015 | 1494, 14031 |
| 035011 | 1 | 14247 | [solved](14247-termination.md) |
| 035015 | 1 | 13815, 40374 | [solved](13815-40374-price.md) |
| 035112 | 1 | 13173, 17262, 25803 | [solved](17262-zero-positions.md) |
| 035411 | 1 | 2469, 10134, 14235 | [solved](three-table-arguments.md#10134-keeps-the-same-number-of-three-bit-blocks) |
| 035513 | 2 | 10257, 13377, 25902 | [solved](25902-28350-zero-runs.md) |

The [arithmetic catalogue](small-machine-arithmetic.md) gives a recurrence
and an exact test for possible outputs for every code in the last column.
It includes [Wolfram Language functions](../notebooks/SmallMachineArithmetic.wl)
for evaluating the maps.

### Why fifteen questions disappear

[Ten reductions](../lean/SmallMachineFactors.lean) use
$\pi_n(x)=\lfloor x/2^n\rfloor$ for $n=0,1,2$. We verify
$\pi_n F_c=F_d\pi_n$ on all inputs. Every input for $d$ can be lifted,
and deleting a fixed number of wires preserves escape. For example,

$$\lfloor F_{18015}(x)/2\rfloor=F_{1494}(\lfloor x/2\rfloor).$$

Two pairs even have identical tick functions. The first output bit that
would distinguish them is discarded.

For five more pairs we use the same idea after entry into a particular
class. For 5022, 11502 and 19278, an escaping orbit must eventually
reach an odd value. While the input is even and positive, one trailing
zero disappears per tick. Once odd, the low one stays fixed and the
remaining wires follow 17169, 23649 and 321 respectively.

For 28935 and 28940 we need two low ones. A score on the low seven
bits cannot increase while the orbit avoids that class. Every visit
to $2\bmod 4$ strictly reduces the score. An escaping orbit avoiding
two low ones would therefore eventually stay in residues 0 and 1 modulo
4. The positive suffix above those two bits would then lose one trailing
zero at every tick forever. This is impossible. Once the low bits are
both one, the remaining wires follow 17169 and 23649 respectively.
The proof checks every continuation of the low seven bits using the
two choices for the eighth input bit.

## Gray code solves 29132

Let $G(x)=x\mathbin{\mathrm{XOR}}\lfloor x/2\rfloor$ be ordinary Gray
encoding, $M_d=2^d-1$ and $r$ the number of low ones in $x$.
The [decoded rule](../lean/SmallMachineGrayRule.lean) is exactly

$$F(x)=G(x)\mathbin{\mathrm{XOR}}M_{r+1}.$$

A word strictly below $M_d$ cannot leave the $d$-bit range in one tick.
A rising orbit must therefore pass through the particular word $M_d$.
We only need to understand these words at arbitrarily high boundaries.

Choose $N$ a power of two, $N\ge4$, and $H=2^{N-1}$. If $R$ shifts right
one wire then $G=I+R$ over the binary field. Squaring cancels the two
middle terms, so $G^N=I+R^N$. In particular $G^N(H)=H$.

Starting at $M_{N-1}$ the correction loses one wire per tick. For
$0\le t\le N$ the orbit is exactly
$G^t(H)\mathbin{\mathrm{XOR}}M_{N-t}$. To see the induction, the
lowest lit bit of $G^t(H)$ is at position $N-1-t$ for $t<N$. Applying
the mask leaves exactly $N-1-t$ trailing ones. This determines the
next correction. At time $N$ the mask is gone and the orbit reaches $H$.
Starting at $H$ the correction to $G^t(H)$ is 1 on tick one and 2 on
ticks 2 through $N-1$. At tick $N$ it cancels and $H$ returns.

At $N=8$ the two stages are

~~~text
127 → 191 → 159 → 239 → 135 → 203 → 169 → 254 → 128
128 → 193 → 162 → 242 → 138 → 206 → 168 → 253 → 128
~~~

An orbit below that boundary either stays below it or reaches the
displayed cycle. The same proof works at every power of two.
[Lean proves](../lean/SmallMachineGray.lean) that every input fitting in
$n\ge1$ bits stays within $2n$ bits, and that $H$ has **least** period
$N$ for powers of two $N\ge8$. The cycle lengths are unbounded despite
eventual cycling on every finite input.

[A second proof](29132-shut-door.md) needs no Gray code and improves the bound
from $2n$ to $n+2$ bits. It also shows that after one tick the width rounded up
to an even number never rises.

## Why start with copy-flip?

Of the remaining three rules passing the parity test, one has
[nondecreasing width](../lean/SmallMachineRemainder.lean), and one is a
[permutation of the nonnegative integers](../lean/SmallMachinePermutation.lean).
Shortcut Collatz both increases and decreases width and can merge two
orbits. The copy-flip family has all these features. The choice of 1494
fixes zero, uses a genuine input-dependent first transition and covers
18015 by projection. The case 14031 starts in a different phase.

In 1494, copy through the next one, flip the next bit and, if that bit
was zero, flip one more. Then restart the copying rule. Drop the first
emitted bit when forming the new word. For example, both 2 and 25 go
to 7. [Claude's account](small-machines.md) gives the width changes
and experimental results. Its choice as closest is a judgment based on
the stated properties. No claim about relative proof difficulty follows.

**A stronger backward property.** [Lean proves](../lean/SmallMachineParents.lean)
that any prescribed finite sequence of parity readings and any finite
endpoint have exactly one finite starting value, for all three phases.
In particular every endpoint has exactly one even and one odd predecessor.
An inverse scan with zeros remaining in the output needs at most one more
nonzero input bit. This last fact is essential. Invertibility on infinite
streams alone does not ensure a finite preimage.

For shortcut Collatz every target $y$ has the even predecessor $2y$,
while the odd one $(2y-1)/3$ exists only for $y\equiv2\bmod3$. At 7
there is only the even predecessor 14. In copy-flip one can choose the
endpoint freely after fixing a parity word. In Collatz the endpoint
must also pass a divisibility test. This is a precise difference between
the two backward problems.

**What the dropped bit changes.** Keep the first output of 1494 instead,
calling this full scan $A$. [Lean proves](../lean/SmallMachineCopyRaw.lean)
that *every positive input escapes* under $A$. On a positive input the
width moves by $+2$ or $-1$. A return must have period divisible by 3.
Yet every $m$-bit prefix returns after $2^m$ steps, by induction on the
wires. For $0<x<2^m$ these facts force $A^{2^m}(x)\ge2^m$. In particular
no positive orbit is bounded.

For the original tick $F$, padding with $h$ low zeros gives
$F^t(2^h x)=2^{h-t}A^t(x)$ for $t\le h$, as in
[Claude’s Section 4b](small-machines.md). The net gain is
$w(A^t(x))-w(x)-t$. Escape of $A$ alone gives no control over the
subtracted $t$. Establishing unbounded net gain over varying $x,t$
would rule out a uniform additive bound on width. Even that would leave
the question of a single escaping input open.

## Verification

To check the current lists, the parity comparison and the removal of
14247, run these commands from the repository root.

~~~sh
lake build --wfail SmallMachine14247Census
lake env leanchecker -v SmallMachinePairCensus SmallMachine14247Termination SmallMachineMethodAudit SmallMachine14247Census
~~~

The earlier audits reproduce the intermediate counts at each stage.

~~~sh
python3 -B claude/machines/audit_families.py
python3 -B claude/machines/audit_17262.py
python3 -B claude/machines/audit_three_tables.py
python3 -B claude/machines/audit_run_readings.py
python3 -B experiments/SmallMachine40554Audit.py
~~~

The [first audit](../claude/machines/audit_families.py) builds in a temporary
directory, inspects the axioms of the main results, independently computes
the six possible state labelings and checks the examples using the original
table decoder. The earlier [cycling](../claude/machines/audit_cycles.py)
and [escape](../claude/machines/audit_escape.py) audits connect the lists
to the original enumeration. The [second audit](../claude/machines/audit_17262.py)
checks 17262 and its transfers. The [third audit](../claude/machines/audit_three_tables.py)
checks the five additional tables. The [run audit](../claude/machines/audit_run_readings.py)
incorporates the 23649 family and checks the proofs on 13820 and 14247.
The [return audit](../experiments/SmallMachine40554Audit.py) checks 40554,
315, the transfer to 28706 and the remaining list.
