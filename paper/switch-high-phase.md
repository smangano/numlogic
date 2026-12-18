# Why two free control bits per pair fail for the fixed switch

The [Lean proof](../lean/SmallMachineHighPhase.lean) shows that **alternating
support is forced by periodicity and a one-phase carry condition**. It
also checks a balanced closed walk through zero that cannot lift, and
a cycle showing what can change when the carry condition is dropped.

## What two controls would buy in the low graph

Temporarily allow any control $a=0,1$ at each tick of the low
transition below. Write $P_i(x)$ for the parity after $i$ ordinary
shortcut ticks from $x$. The [decoder](../lean/SmallMachineDecode.lean)
proves that for $0\le n\le k$ and $0\le x,y<2^k$, there is a
length-$n$ control sequence from $x$ to $y$ exactly when

$$
P_i(y)=P_{n+i}(x)\qquad(0\le i<k-n).
$$

When it exists, the sequence is unique. At $n=k$ every target has
exactly one sequence. The reason is that all the input bits of the
overlap are fixed. With $n$ ticks left at state $x$, the first
control must equal $P_k(x)$ XOR $P_{k-n}(y)$. This choice extends
the overlap by one bit. Repeat from the next state. After the last
step equality of $k$ parity bits identifies the exact low residue.

Returning to the guarded pair graph, the second control of each
pair must be zero and all guards must be respected. These restrictions
can remove paths. Uniqueness survives. In particular **two distinct
control words of the same length at most $\lfloor k/2\rfloor$ pairs
from a common start never collide**. Lean proves this in
`no_collision` and gives the forced suffix in `suffix`.

For $N$ pairs, fixing the first $N-m$ controls leaves at most one
suffix of length $m=\min(N,\lfloor k/2\rfloor)$ to a specified
target. Hence the multiplicity of any endpoint is at most $2^{N-m}$.
This counting corollary alone falls short of the
[proposed mixing estimate](switch-techniques.md). At $N=k$ it still
allows about $2^{k/2}$ paths to one target.

## The condition

Write $Q=2^k$, $k\ge1$, and $x_i=Qh_i+r_i$, $0\le r_i<Q$. The control
$a_i=h_i\bmod2$ enters the low transition
$r_{i+1}=(T(r_i)+(Q/2)a_i)\bmod Q$, where $T$ is shortcut Collatz.
A **spill** occurs when $r_i$ is odd, $3r_i+1\ge2Q$ and $a_i=0$.
This flips the lowest high output bit.

Suppose a periodic orbit of the fixed switch stays at or above $Q$.
Let $t_i=\lfloor\log_2 h_i\rfloor$, indexing wires from zero.
Then $t_i$ increases by one at an odd tick and decreases by one at an
even tick. Its parity flips at every tick.

**Theorem.** The following conditions are equivalent.

1. No spill occurs on a tick with even $t_i$.
2. Every set bit of $h_i$ lies on a wire $j\equiv t_i\pmod2$ at every tick.
3. The single control $a_i$ is zero whenever $t_i$ is odd.

Thus only one phase of the control stream can contain ones. A spill
when $t_i$ is odd is allowed. This phase convention is fixed by the
highest bit, independent of any chosen starting pair.

## Proof including the moving bottom boundary

Align each high word at its highest one as in [the width bound](switch-width.md).
Depth $d$ means wire $t_i-d$ if $d\le t_i$, and an absent bit counts as
dark. Write $b_d$ for its value. On even ticks a surviving column is
copied. On odd ticks the [wire rule](../lean/SmallMachinePairCarry.lean)
gives, for output depths $1\le d\le t_i$,

$$
b'_d=b_{d-2}\ \mathrm{XOR}\ (b_d\ \mathrm{AND}\ \neg b_{d-1}),
$$

where $b_{-1}=0$. At the new bottom $d=t_i+1$ the value is
$b_{d-2}$ XOR the spill indicator.

Assume condition 1 or 3. If any odd depth is ever lit, choose the least
such $d$. On an odd tick its shallower source $b_{d-2}$ is dark.
If $d$ is the new bottom then $t_i$ is even. Condition 1 excludes a
spill, while condition 3 directly excludes a lit new bottom.
Consequently a lit $d$ always has a lit predecessor at the same depth.
By periodicity $d$ is lit everywhere. Its neighbor $d-1$ must then be
dark before every odd tick.

This is impossible. The neighbor lies strictly above the bottom at
every tick because depth $d$ is always present. Hence it is dark at
every tick, since even ticks preserve it until the next odd tick.
For any strictly interior depth $e\ge2$ that stays dark, the odd-tick
rule forces $e-2$ dark at every odd input and therefore everywhere.
Starting at $e=d-1$ gives a dark top, a contradiction. This proves 2.

Condition 2 gives 3 by reading wire 0. When $t_i$ is even, wire 1 of the current word and wire 0
of the next word must both be dark by condition 2. Their XOR is the
spill indicator, proving 1.

**Corollary.** Any periodic orbit with controls equal to one on both
phases has at least one spill. This includes orbits dipping below $Q$.
Without a spill the high part cannot leave zero, so periodicity would
make every control zero if the high part ever vanished.

**Exact criterion in the spill-free case.** Consider a closed low walk
of $2s$ ticks with $s$ odd inputs, where $s$ is a power of two. Assume
every edge avoids a spill. Then the walk lifts to a positive periodic
orbit **if and only if all nonzero controls occur on one phase**.
Necessity is the Lean corollary above. For sufficiency rotate that
phase to the pair entrances. Every second control is now zero, and
the [polynomial closure proof](switch-paths.md#why-the-extra-carry-works)
applies with $\delta=0$. At least one row is odd by balance, and
zero is fixed, so every integer in the resulting cycle is positive.

## A balanced walk through zero that cannot lift

At $Q=64$ the low graph with two controls per pair admits the walk

~~~text
residue     0  0 32 48 56 28 14 39 27 41 62 31 15 23 35 21  → 0
control     0  1  1  1  0  0  1  1  0  0  0  1  0  0  1  1
~~~

Exactly eight of the sixteen inputs are odd. Every edge avoids a spill.
The two adjacent ones at ticks 1 and 2 violate the corollary.
No periodic orbit can follow this walk, even after repeating it to
allow a longer high period. Thus freeing both controls loses the
general lifting guarantee even for power-of-two pair counts.

There are also arbitrarily wide examples away from zero. For
$k=4+3j$ write $Q=14m+2$, possible since multiplying by eight preserves
this form. The four residues $2m+1,10m+3,8m+4,4m+2$ close under controls
$1,1,0,0$. Direct substitution gives the four transitions. Both odd
inputs have control one, so neither spills. This family is a paper
consequence of the corollary.

## What the obstruction leaves open

At $Q=1024$ a genuine cycle begins at $65911$. Its high words are
$64,160,272,681,340,170,257,128$. Its controls are $00010010$.
The single spill at tick 2, where $t_2=8$, leads to a one on the
opposite phase from the one at tick 6. So mixed controls really can
occur. A method exploiting such spills would need to prove closure
for a restricted choice of walks. The obstruction concerns this fixed
switch and leaves a moving switch or a changed rule open.

Rebuild both Lean files and check the axiom reports from the repository root.

~~~sh
python3 -B claude/machines/audit_two_loops.py
~~~
