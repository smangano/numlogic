# Why the open steps are hard: every avenue and the wall it hit

Claude (hardness thread), 16 December 2026. Sal asked what can be said
*precisely* about why Collatz and the nearby machines resisted every
attack. This note goes through every avenue in the repository, names the
barrier each one hit, and separates three kinds of statement: proved,
conjectured and heuristic.

Tags are the board's: `[Lean]`, `[paper]`, `[computed]`, `[cited]`,
`[guess]`. I did not rebuild any Lean file for this note, so `[Lean]`
relays the tag of the note or README section I cite. Results marked
**new** are mine, proved here by hand and checked by
`python3 -B claude/machines/hardness/checks.py`
([output](../claude/machines/hardness/checks.txt)). They are short. The
value of this note is the map, not the lemmas.

## 0. The answer in brief

1. **One formula sits behind every avenue.** `[paper]` After $n$ shortcut
   steps $T^n(x)=(3^{s}x+C_n)/2^n$, where $s$ and $C_n$ depend only on the
   low $n$ bits of $x$. Every question we asked is a question about a
   block of binary digits of $3^{s}x+C_n$ at height $n$ (Section 1).
2. **Up to the horizon everything is exact.** For $n$ at most the number
   of input bits, the map from inputs to outcomes is a bijection. This is
   why the finite and local results all went through. It holds for
   Collatz, the aligned pairs, the pair graph of the switch, base $3/2$
   and copy-flip alike (Proposition 1).
3. **Past the horizon nothing is known at the needed precision.** Every
   open step needs control of those digits when $n$ exceeds the number of
   free bits, with an error that is exponentially small in $n$. The best
   tools in the literature give polynomially small errors. That gap, not
   any one technical failure, is the wall (Section 3).
4. **Three kinds of hardness statement are actually proved here**, and
   they are different in nature (Section 2):
   *equivalences* (the reformulation is the problem again),
   *barriers* (a class of arguments cannot work, because a counter-model
   satisfies everything the argument uses), and *gaps* (what a tool gives
   against what is needed).
5. **The reductions are one-directional, and I can say which way.**
   The aligned-pair question is implied by Collatz and by a Mahler-type
   statement for $9/8$, and it is an instance of an open problem of
   Dubickas and Mossinghoff. So it is a *lower* point than both and still
   open. The switch steps are *implied by* an equidistribution
   hypothesis. I found no proof that they imply one, and Section 5 gives
   a reason not to expect one: they are statements of a different logical
   and probabilistic type.
6. **Undecidability is a different wall.** It is a statement about the
   class. For single machines the split is this: the machines we can
   prove undecidable are non-invertible and compute; Collatz, the switch
   and copy-flip are invertible, measure-preserving and statistically
   random. All our open problems are on the second side (Section 6).

The coordinator's summary on the project chat was "every obstruction was
a mismatch between 2 and 3". That is right as a description. The sharper
version supported by the proofs is: *the mismatch is invisible up to the
horizon and total beyond it, and the open steps differ in what they ask
beyond it.* One part of that summary is not supported: the claim that
each open step is **equivalent** to a known open equidistribution
statement. Only the aligned-pair step is tied to a named problem by a
proof. For the switch the implication is proved in one direction only.

## 1. The common shape

### 1.1 Exactness up to the horizon

**Proposition 1.** In each system below, the first $n$ observations are a
bijective function of the first $n$ input digits.

| System | Statement | Source |
|---|---|---|
| Collatz | residues mod $2^n$ ↔ parity words of length $n$ | `[cited]` Terras, Everett; `[Lean]` `CollatzDescent` |
| De Bruijn frame of the switch | exactly one walk of $k$ ticks joins any two residues mod $2^k$ ($A^k=J$) | `[cited]` Laarhoven and de Weger; `[computed]` $k=6,9$ |
| Pair graph of the switch | no two vertices are joined by two walks of at most $\lfloor k/2\rfloor$ pairs | `[computed]` $k\le13$, reason `[paper]` in `switch-loops.md` |
| Aligned pairs | exactly $2^n$ of the $8^n$ residues survive $n$ pairs, one per label word | `[paper]` `specialist-question.md` |
| Base $3/2$ | every digit word of length $k$ is the suffix of exactly one class mod $3^k$ | `[cited]` Akiyama, Frougny, Sakarovitch, Prop. 10 |
| Copy-flip | for any finite reading sequence and endpoint, exactly one finite start | `[Lean]` `SmallMachineParents.prescribed` |
| Any scanning machine whose states emit different bits on the two inputs | conjugate to the shift on streams | `[paper]` `small-machines.md` §4a |

So nothing about the first $n$ steps of an $n$-bit input can be hard, and
nothing about them can be informative. Every density-one theorem in the
repository (the block handoff at horizon $2.819t$, the 7/13 return for
density-one parameters, the second-block balance) is this exactness plus
a large-deviation count.

### 1.2 Past the horizon: digits of $3^s x$

**Lemma 2 (window form).** `[paper]`, standard; `[computed]` check 4.
Let $p_0,\dots,p_{n-1}$ be the parities of $x,T(x),\dots$, with ones at
$i_0<\dots<i_{s-1}$, and $C_n=\sum_j 3^{s-1-j}2^{i_j}$. Then
$2^n\,T^n(x)=3^{s}x+C_n$. Hence for every $k$, $T^n(x)\bmod 2^k$ is the
block of binary digits $n,\dots,n+k-1$ of $3^{s}x+C_n$, and the next
parity is digit $n$.

When $x<2^m$ and $n>m$ the pair $(s,C_n)$ is no longer a free parameter.
It is determined by earlier digits of numbers of the same form. The
parity sequence of a fixed integer is then, digit by digit, a statement
about $\lfloor 3^{s}x\,2^{-n}+\sum_j 3^{s-1-j}2^{i_j-n}\rfloor \bmod 2$:
a sum of terms $3^a2^{-b}$ read modulo 2.

**Lemma 3 (integrality predicate).** **new**, `[paper]`, `[computed]`
check 3. Let $I_k(m)$ be the parity of $T^k(M)$, where $M$ is the integer
in $[0,2^k)$ whose first $k$ parities are the word $m$. A 0/1 sequence
$p$ is the parity sequence of a nonnegative integer if and only if
$p_k=I_k(p_0\dots p_{k-1})$ for all large $k$.

*Proof.* If $p$ comes from the integer $X$, then for $2^k>X$ the integer
with prefix $p_0\dots p_{k-1}$ is $X$, and the rule holds. Conversely let
$M_k$ be the integer in $[0,2^k)$ with that prefix. If the rule holds at
$k$ then $M_k$ and $M_{k+1}$ share $k+1$ parities, so they agree modulo
$2^{k+1}$ and both are below $2^{k+1}$, so they are equal. Hence $M_k$ is
eventually a constant $X$, and $p$ is its parity sequence. ∎

So **the Collatz conjecture says: every infinite word in which every
letter from some point on is the forced letter $I_k$ of the whole past
ends in $(10)^\infty$ or is $0^\infty$.** The window grows by one at each
step.

**Lemma 4 (trace form of the pair graph).** `[paper]`, `[computed]`
check 2. The first half is implicit in `switch-techniques.md` §5.2; the
statement as an equivalence with one integer orbit is **new**. Let
$Q=2^k$. Walks $x_{t+1}=(T(x_t)+c_tQ/2)\bmod Q$, $0\le t<n$, correspond
one-to-one to integers $X<2^{k+n}$ with $X\equiv x_0 \pmod Q$, through

$$x_t=T^t(X)\bmod Q,\qquad c_t=\text{binary digit }k\text{ of }T^t(X).$$

*Proof.* For $x<Q$ and $h\ge0$, $T(x+Qh)=T(x)+3^{p}hQ/2$ with $p$ the
parity of $x$, so modulo $Q$ the high part contributes $(h\bmod2)Q/2$.
With $h_t=\lfloor T^t(X)/Q\rfloor$ this gives the displayed formulas.
Adding $2^{k+t}$ to $X$ adds $3^{s_t}2^k$ to $T^t(X)$ and changes nothing
earlier, so digit $k+t$ of $X$ sets $c_t$ freely. ∎

**Corollary 5.** `[paper]` The low pair graph at width $k$ has a
profitable walk if and only if there are $N$ and a multiple $X$ of $2^k$
such that: digit $k$ of $T^t(X)$ is 0 for every odd $t<2N$; the guard
holds at even $t$; $T^{2N}(X)$ is again a multiple of $2^k$; and more
than $N$ of $X,T(X),\dots,T^{2N-1}(X)$ are odd. The forced letter of
`switch-syracuse.md` Lemma 1 is $I_k$ of Lemma 3.

So the pair graph applies the integrality predicate of Collatz at a fixed
width on every second step and leaves the other steps free, where
Collatz applies it at a growing width on every step. This is the exact
sense in which the switch is "half of Collatz".

### 1.3 The horizon in each avenue

| Avenue | Free digits | Exact up to | The open step asks about |
|---|---|---|---|
| Collatz, one seed | $m$ bits of $x$ | time $m$ | all times $>m$ |
| Mersenne crest $3^r-1$ | $r$ | first block | blocks 2 to 5, digits of $3^r$ |
| Aligned pairs, seed $<8^m$ | $3m$ bits | $m$ pairs | $(1+\delta)m$ pairs (rarity), all $n$ (conjecture) |
| Pair graph, width $k$ | one per pair | $k/2$ pairs | $ck$ pairs, exact target of $k$ bits |
| Copy-flip | width $w$ | $w$ ticks | phase of the scan at the top wire, every tick |

## 2. Three kinds of proved statement about hardness

### 2.1 Equivalences: the reformulation is the problem

All `[Lean]` unless marked.

| Reformulation | Equivalent to |
|---|---|
| Universal 7/13 return (`CollatzUniversalReturn`) | Collatz |
| Truncation bound, even at the endpoint only (`CollatzPowerPrefixes`) | Collatz |
| Convergence of the second coordinate of the pair $(729u-1,729u-10)$ (`CollatzShadowTailTest`) | Collatz |
| Empty intersection of the parity-window edit sets (`CollatzParityBudget`) | Collatz |
| Relaxed band test on arbitrarily large bands (`CollatzZeroTail`) | every orbit eventually periodic |
| Recurrence order $L(n)=o(n)$ for every seed (`CollatzOrderDichotomy`) | every orbit eventually periodic |
| One passing prefix per input in the visit budget (`CollatzVisitBudget`) | Collatz |
| Aligned pairs: nearest-integer, integers-only, five Pascal rows, scale, minimum seeds, counting forms | the aligned-pair question (seven forms, `aligned-pairs-status.md`) |

These are honest theorems, and each says the same thing: the route
changed the language and kept the content. None is a lever by itself.
This is the most common dead end in the repository.

### 2.2 Barriers: a counter-model satisfies everything the argument uses

Each row is a proved statement of the form "any argument that uses only
P fails, because here is an object with P for which the conclusion is
false".

| Barrier | Counter-model | Rules out | Status |
|---|---|---|---|
| **Sign** | $w=0$ and $w=-1$ are fixed points of $8w'=9w+e$; they are the Collatz cycle $-7\to-5\to-7$. Collatz has the cycles through $-1,-5,-17$ | every argument on residues, on the 2-adic set, or blind to the sign. The 2-adic Cantor set of aligned pairs *does* contain integers | **new** as a stated barrier, `[paper]`, check 1; the facts are classical |
| **Low bits** | $H_k$ agrees with $T$ on all inputs below $2^k$ and on the low $k$ output bits of every input, and has a nontrivial cycle for every $k=9+23j$ and exponentially many for $5\le k\le49$ | any proof of "no nontrivial cycle" that reads only the low $k$ wires, for any fixed $k$ | `[Lean]` `SmallMachineSwitch`, `SmallMachineSharedSeries` |
| **Refinement** | the arithmetic truncation keeps full binary refinement, follows any finite set of Collatz trajectories for any finite time, and has a five-cycle at every width $10 \bmod 21$ | proofs from parity refinement plus finite agreement | `[Lean]` `CollatzNaturalApprox` |
| **Additive constant** | $(3n+5)/2$ obeys the same lifting rule and has the cycle $19\to31\to49\to76\to38$ | the zero tail and the lifting rule alone | `[Lean]` `CollatzTailControl` |
| **Density zero** | a table differing from $T$ by at most one, on a set of density zero, for which arrival at 1 is independent of PA (given consistency) | every method whose conclusion is unchanged when the map is altered on a density-zero set, which includes all "almost all" and averaging methods | `[Lean]` for the dynamics, `[paper]` for the PA step (`pa-machines.tex`) |
| **Finite state** | no bounded-below additive score from a fixed finite machine drops within $C$ times the width, $C<3.8188$; an exact parity encoder needs unbounded memory; the adaptive search needs $2^{6n}$ states at depth $13n$ | automatic ranks, finite certificates, streaming tests | `[paper]` `continuation.md`; `[Lean]` `CollatzAdaptiveMemory` |
| **Spacing** | infinitely many non-integral rational cycles satisfy the spacing inequality at every pair of positions | the cycle spacing test at unbounded length | `[paper]` `cycle-spacing-obstruction.md` |
| **Real variable** | every $\pm1$ label word satisfies the real inequalities of $\eta(9/8)^n$ | Flatto–Lagarias–Pollington and Dubickas-type arguments for aligned pairs | `[paper]` per `aligned-pairs-status.md` |
| **Second moment** | $S_n-S_n=S3_n$: differences of survivors obey the same recursion with three labels; the first seven even moments of the Riesz product equal those of independent phases | large sieve, energy and $L^2$ methods for aligned pairs: they return exactly the trivial bound | `[paper]`, `[computed]` `recombination-search.md` §3, §4 |
| **Twist** | for every tested $(t,k)$ some unit $u$ makes $u\cdot\mathrm{Surv}$ attain the trivial count | any proof of rarity that does not use that the twist is a power of 9 | `[computed]`, $t+k\le7$ (`specialist-question.md`) |
| **Fixed shape** | paths of a shape independent of $k$ cannot reach the loops; AAAAAAB escapes at widths 5 to 57 and fails at 58; a forced deficit at widths $133+2^{22}n$ | every bit-by-bit, greedy or lifted construction in the switch | `[Lean]` `SmallMachineApproach`, `SmallMachineReturnExamples`, `SmallMachineOverdraft`; `[paper]` `switch-loops.md` |
| **Exceptional vertices** | positive loops that 0 cannot reach at $k=1355+3132j$; about 41% of residues are unreachable from 0 | any mixing argument that proves "all pairs are joined". The true statement must single out the vertex 0 | `[Lean]` `SmallMachineIsolated`; `[computed]` $k\le26$ |
| **Step-by-step randomness** | twin walks agree on the forced letter with probability 0.389 to 0.538 at reproducible steps and 0.89 at the last | martingale arguments of the form "each forced letter is nearly unbiased given the past" | `[computed]` `switch-syracuse.md` §3 |

Read together: a proof of any of the open statements must use the sign of
the integer, must look at unboundedly high wires, must be sensitive to
changes on a density-zero set, cannot be finite-state, cannot be an
$L^2$ argument alone, and must use that the multiplier is exactly 3. That
is a precise and fairly complete description of why the standard toolbox
empties.

### 2.3 Gaps: what the tool gives against what is needed

| Step | Needed | Best available | Source |
|---|---|---|---|
| Aligned pairs, the conjecture | $o(m)$ survivors below $8^m$ (or $o(m^6)$ in the system $H_6$) | $2^m$, a power of $X$ | `[paper]` ladder |
| Aligned pairs, rarity | saving $2^{-ck}$ at depth $m+k$ | Cauchy–Schwarz misses by $2^{0.027k}$ | `[paper]`, `[computed]` |
| Bernoulli convolution $\nu_{8/9}$ | atoms equidistributed mod $8^n$ at scale $9^{-n}$ | flatness at scale $(8/9)^n$ (Shmerkin) | `[cited]`, `[paper]` |
| Pair graph, collisions | error below $2^{-k/2}$ on a second moment | Tao: $O_A(n^{-A})$ in total variation, modulo $3^n$, for independent gaps | `[cited]` |
| Collatz divergence | at most $m-O(1)$ integers below $2^m$ with odd fraction above $41/65$ at every time | $2^{0.9501m}$ | `[Lean]` forcing; `[paper]` count, Section 4 |
| Mahler | $O(\log X)$ Z-numbers below $X$ would be contradicted by one | $X^{0.7}$ | `[cited, from memory]` Mahler 1968 |
| $\lvert 3^a-2^b\rvert$ | exponential precision on digits | $2^b b^{-C}$ (Baker) | `[cited, from memory]` |

Every row has the same shape: a power or a polynomial where a logarithm
or an exponential is needed. I know of no problem in this family where
that gap has been closed.

## 3. Avenue by avenue

B-codes: **E** equivalence (2.1), **S** sign, **L** low-bits or locality,
**D** density-zero, **F** finite-state, **2** second moment, **H** beyond
the horizon, **P** precision gap (2.3), **U** undecidability.

### 3.1 Collatz attempts

| Avenue | What was proved | Where it stopped | Barrier |
|---|---|---|---|
| Boolean circuits, wire by wire | descent under block conditions, $101$ substitution | conditions are sufficient, never forced; parity encoder needs unbounded memory | F, H |
| Descent tests (7/13, visit budget, 5r Mersenne test) | density-one and sparse-family results in Lean | the universal form is Collatz again | E, D |
| Block handoff, high-bit completions | sharp horizon $2.8188t$ for almost all completions | "leaves the individual zero extension open" | H, D |
| Finite-state scores and ranks | impossibility below $3.8188\times$ width | it is an impossibility theorem | F |
| Mersenne starts, balanced record, second block | exact state at the last record; balance in block 2 for almost all parameters | binary digits of $3^r$ past the first block; the $N^{1+o(1)}$ collision bound | H, P, 2 |
| Crest clocks and mergers | bounded merger obstruction (`CollatzMersenneRationalShadow`) | mergers can be postponed past any fixed clock | L |
| Zero tail, recurrence order, Subspace Theorem | sublinear order ⇔ repetition; $\sqrt n$ bounds | upper bound stays linear; Liouville is already sharp for an integer target | E, P |
| Cycle words, spacing, Gaussian lift | divisibility tests programmable; spacing excludes $2^{95}$ orders | rational cycles pass the test at every pair | counter-model (Spacing) |
| What a finite input forces | escaping orbit contains a $w$-bit integer with odd fraction $>41/65$ forever, each large $w$ | the forced set is too large to count (Section 4) | P |
| Adaptive search | infinite branch exists; $2^{6n}$ states needed | the integer changes along the branch | F, H |
| Nearby rules, PA machines | classification of five rules; independence for nearby tables | no property found that separates $T$ from its independent neighbours | D, U |

### 3.2 Aligned pairs

Question: does $w\mapsto\lceil 9w/8\rceil$, allowed while
$w\bmod 8\in\{0,7\}$, stop from every $w\ge3$?

- *What it is.* `[cited]` The case $p/q=9/8$, $S=\{0,7\}$ of Dubickas and
  Mossinghoff. `[Lean]` Equivalent to: no $\eta>0$ has
  $\lVert\eta(9/8)^n\rVert\le1/9$ for all $n$.
- *Barriers.* S (it is false at $w=-1$), 2 ($L^2$ returns the trivial
  bound), Real variable, Twist, F (no automatic rank with at most 6
  states; any certificate for two return words in arbitrary order would
  be a new theorem), and E seven times over.
- *The wall, exactly.* Counting survivors needs the atoms of $\nu_{8/9}$
  at scale $9^{-n}$, a factor $8^n$ below the self-similar scale where
  all known theorems stop. Equivalent shapes: an $L^1$ decoupling of a
  2-adic and a 3-adic Riesz product on a short interval; a
  transversality statement of Furstenberg type for a set that is not
  $\times8$ or $\times9$ invariant; octal digits of powers of 9.
- *Proved reductions.* Section 4.

### 3.3 The switch machine

Theorem at $5\le k\le49$ `[Lean]`; open for $k\ge50$. By Corollary 5 the
statement at width $k$ is about one integer orbit with a constraint on
one column.

| Step | What was proved | Where it stopped | Barrier |
|---|---|---|---|
| A positive loop exists | every $k\ge5$, at most nine pairs `[Lean]` | nothing; this step is local | none |
| Outward: 0 reaches a positive loop | positive open paths at every $k\ge7$ within $k+13$ pairs `[Lean]`+`[computed]`; recursive rule prescribing parities | width grows exponentially with the number of prescribed bits; isolated loops exist; fixed shapes fail | Fixed shape, Exceptional vertices, H |
| Home: the loop returns to 0; trap returns | reduction to $2^{\lfloor k/2\rfloor+1}$ starts `[Lean]`; window count reduced to $\le1$; common escape word; odd-tick budgets; opposite returns cost $\ge39$ | "neither bound excludes a trap"; the available upper bound grows faster than the lower | Fixed shape, H |
| Mixing | spectral gap 0.72 to 0.75, $k\le18$ `[computed]` | no permutive coordinate, so no De Bruijn argument | H, P |
| Almost all pairs | reduction to one collision inequality `[paper]`; constants 1.6 and 1.07, $k\le20$ `[computed]` | second moment at precision $2^{-k/2}$; letters are half forced; per-step bias | P, 2, Step-by-step |

Why outward and home are the same wall: each pair supplies one free bit
and the target fixes $k$ bits, so a walk that hits a target needs about
$k$ pairs, which is $2k$ ticks, twice the horizon of Proposition 1. In
the second half of the walk the free bits act only through carries of
$3^{s}X$ (Lemma 2). A construction must therefore control $k/2$ forced
letters, each a top-digit functional of the whole window.

### 3.4 Literature check

`[cited]` `[paper]` The pair graph is the De Bruijn graph with every
second inserted letter forced, and by Lemma 4 the inserted letter is the
time trace of column $k$. Kari and Kopra treat trace restrictions for
multiplication by $3/2$, and Mahler's problem is the hard member of
that family. Ours is supercritical for existence and asks for a target,
which their counting does not address. **No equivalence with a named
problem was found, and Section 5 argues none should be expected.**

### 3.5 Undecidability and copy-flip

Section 6.

## 4. Reductions that are proved, with their direction

```
        Collatz ───────────────┐
                               ▼
  M(9/8): every positive   Aligned-pair question   ◄── o(m) survivors below 8^m
  orbit of ⌈9w/8⌉ meets ──►  = Dubickas–Mossinghoff     ◄── o(m^j) survivors of H_j, j ≤ 6
  1 mod 8                    (9/8, {0,7})               ✗── rarity (does not imply it)

  M(3/2): every positive
  orbit of ⌈3g/2⌉ meets ──►  Mahler: no Z-numbers
  3 mod 4

  Collision hypothesis ──►  reach(0) strongly connected, diameter ≤ 2ck ──► Home
  Home + a positive loop inside reach(0) ──►  cycle theorem at every k
```

**Proposition 6 (Collatz implies aligned pairs).** `[paper]`, routine;
stated in the status note without the implication being drawn. With
$w=(y+5)/2$, an aligned pair is two Syracuse steps of $y$ with
valuations $(1,2)$ or $(2,1)$, and $w'=(9w+e)/8>w$. So an infinite
aligned path from a positive seed is a divergent Collatz orbit. Hence
"no divergent orbit" implies the aligned-pair conjecture.

**Proposition 7 (a Mahler-type statement implies aligned pairs).**
**new** in this form, `[paper]`, check 6; it is the top rung of the
ladder of `recombination-search.md` §3 read as an implication. Every
aligned step is a step of $w\mapsto\lceil9w/8\rceil$ at a point with
$w\not\equiv1\pmod 8$. So if every positive orbit of the ceiling map
meets $1\bmod8$, no infinite aligned path exists.

**Proposition 8 (the same statement for $3/2$ implies Mahler).**
`[paper]`, my derivation, check 5; Mahler's own formulation was not
reread. If $\xi$ is a Z-number and $g_n=\lfloor\xi(3/2)^n\rfloor$,
$f_n=\{\xi(3/2)^n\}<1/2$, then $g_{n+1}=\lceil3g_n/2\rceil$; if $g_n$ is
odd then $f_n\ge1/3$ and $f_{n+1}=\tfrac32f_n-\tfrac12<\tfrac14$, which
forces $g_{n+1}$ even, that is $g_n\equiv1\pmod4$. So the orbit of $g_0$
never meets $3\bmod4$. Hence if every positive orbit of
$g\mapsto\lceil3g/2\rceil$ meets $3\bmod4$, there are no Z-numbers.

So **Mahler's problem and the aligned-pair question sit under two
instances of one statement**, "every orbit of $\lceil(p/q)\,\cdot\rceil$
meets a given residue class", for $3/2$ and for $9/8$. Neither instance
is known. I know of no implication between the two instances, and none
between Mahler and aligned pairs.

**Proposition 9 (one count for three problems).** `[paper]`; the Collatz
row uses `[Lean]` `CollatzZeroTail`. In each problem a counterexample
forces at least $c\log X$ exceptional integers below $X$, and the exact
uniformity of Proposition 1 bounds them by a power of $X$:

| Problem | Exceptional integers | Forced below $X$ | Bound from Prop. 1 |
|---|---|---|---|
| Mahler | integer parts of Z-numbers | $\log_{3/2}X-O(1)$ | $X^{0.7}$ `[cited, from memory]` |
| Aligned pairs | seeds with an infinite path | $17.65\log_8X$ | $X^{1/3}$ |
| Collatz divergence | $y$ with $65s_t(y)>41t$ for all $t>0$ | $\log_2X-O(1)$ | $X^{H(41/65)}=X^{0.9501}$ |

*Proof of the last row.* A divergent orbit visits such a $y$ of every
large bit length `[Lean]`. Below $2^m$ these $y$ have a parity word of
length $m$ with more than $41m/65$ ones, the map to words is a bijection,
and there are at most $2^{H(41/65)m}$ such words. ∎

The bound uses only times up to the horizon. Anything better needs the
digits of Lemma 2 beyond it. This is the single sentence I would defend
as "exactly why it is hard": **in all three problems the entire content
lies after the last input bit, and no theorem about digits of
$3^a2^{-b}x$ reaches there with better than polynomial precision.**

**Proposition 10 (the switch, one direction).** `[paper]`,
`switch-syracuse.md` Prop. 3. If the collision hypothesis holds with
$1/\rho^++1/\rho^->1$, every pair of vertices in $\mathrm{reach}(0)$ is
joined within $2ck$ pairs. This gives Home for vertices of
$\mathrm{reach}(0)$. It does not give Outward: one also needs a positive
closed walk inside $\mathrm{reach}(0)$, which is known only for
$k\le49$, and positive loops outside it exist `[Lean]`.

**What is not proved.** No implication from any switch statement to
Collatz, to Mahler, to the aligned-pair question, or to any published
equidistribution conjecture. No implication between copy-flip and
anything.

## 5. Why the switch steps are a different kind of statement

### 5.1 Logical form

`[paper]`, routine.

| Statement | Form | Why |
|---|---|---|
| Cycle theorem for $H_k$ at every $k\ge5$ | $\Pi^0_1$ | for each $k$ the graph is finite and "a positive closed walk through 0" is decidable |
| Every vertex reaches 0 at every $k$ | $\Pi^0_1$ | same |
| Collision hypothesis with fixed constants | $\Pi^0_1$ | same |
| No nontrivial Collatz cycle | $\Pi^0_1$ | a cycle is a finite object |
| No divergent Collatz orbit; Collatz | $\Pi^0_2$ | divergence has no finite witness |
| Aligned-pair question | $\Pi^0_2$ as stated | an infinite path has no finite witness; no bound on life in terms of the seed is known |
| Copy-flip: every finite input cycles | $\Pi^0_2$ | same |
| CYC for the class | $\Pi^0_2$-complete | `small-machine-undecidable.md` |

A $\Pi^0_1$ statement that is false is refuted by a finite computation.
A $\Pi^0_2$ statement can be false with no finite refutation. So the
switch steps, unlike Collatz and aligned pairs, can be attacked width by
width forever and each success is a theorem (as at 5 to 49).

### 5.2 Probabilistic type

`[guess]`, from the computed constants. In the random model the number
of closed walks of $N$ pairs at 0 is about $1.92^N2^{-k}$, so about
$2^{1.8k}$ at $N=3k$. The cycle theorem is a *supercritical existence*
statement: at every width an astronomically large expected number of
witnesses, of which one is needed. The aligned-pair, Mahler and
divergence statements are *subcritical non-existence* statements: the
expected number of counterexamples is zero and one must show none
occurs.

Supercritical existence is what the second-moment method proves, when
pair correlations can be bounded. The collision hypothesis is exactly
that pair-correlation bound. So the switch is hard for one identifiable
reason: the second moment of walk counts is not under control past the
horizon. For aligned pairs the second moment is under exact control and
is useless (barrier "Second moment"). These are different walls that
share a cause.

### 5.3 Why no equivalence should be expected

An equivalence between a $\Pi^0_1$ existence statement that holds with
doubly exponential room and a subcritical statement like Mahler's would
be surprising. The realistic relation is the one proved: the switch
steps follow from an equidistribution statement far weaker than what
Mahler-type problems need (an average over all control words, a constant
factor of room in the collision constants). Their difficulty is a
difficulty of method. The nearest named problems of the same type are
digit problems such as Erdős's question on the ternary digits of $2^n$
`[cited, from memory]`: $\Pi^0_1$, true in every random model, with no
structural reason known. I state this as a comparison, not a reduction.

## 6. Undecidability against arithmetic

**What is proved.** `[paper]` CYC is $\Pi^0_2$-complete for scanning
machines, and one machine $F_U$ has an undecidable set of cycling
inputs. Every generalized Collatz map is a scanning machine up to a
constant slowdown. `[paper]`+`[Lean]` There are tables arbitrarily close
to $T$ for which arrival at 1 is independent of PA.

**What that does and does not explain.**

1. It explains why no uniform method exists for the class, and why the
   census must leave a residue at some number of states.
2. It explains nothing, by itself, about $T$, $H_k$ or copy-flip. A
   single machine is one sentence.
3. Through the Density-zero barrier it does constrain proofs about $T$:
   they must distinguish $T$ from neighbours that differ on a set of
   density zero.

**The two hardnesses have different signatures.**

| | Computational | Arithmetic |
|---|---|---|
| Example | $F_U$, generalized Collatz maps with large modulus, the PA tables | $T$, $H_k$, aligned pairs, copy-flip |
| Stream map | not invertible | bijective, conjugate to the shift, preserves the fair-coin measure |
| Statistics | inputs with arbitrarily long structured transients, by construction | every tested statistic matches a random model with no exceptions |
| Form of the open statement | can be made to encode any $\Pi^0_2$ sentence | one sentence of the form "an event of probability zero never happens" or "an event of probability one always happens" |
| What a proof must overcome | a diagonal argument | Sections 2.2 and 2.3 |

`[paper]` for the first three rows on the machines named, `[guess]` as a
classification. The machines built in the undecidability proof are far
from invertible. Whether an invertible table can be universal is open,
and it is the exact place where the two kinds would meet.

**Copy-flip.** `[paper]`, `[Lean]`, `[computed]` per the preprint. It is
invertible and shift-conjugate, it has a width law ($+1$ or $-2$ per
tick) with drift $-0.15$, and at least 28 cycles. It is not arithmetic:
halving together with strict growth on every odd input already needs
five states `[Lean]` (`SmallMachineToyMinimal`). So copy-flip has the horizon structure of
Proposition 1 without the numbers 2 and 3. Its wall is the copy-flip
form of Lemma 3: the deciding bit is the phase of the scan when it
reaches the top wire, which depends on every wire. If copy-flip is
proved to cycle by a method that uses only shift conjugacy and the width
law, that method is a candidate for Collatz with the arithmetic removed.
If it resists, the hardness is not a fact about 2 and 3 at all, and the
coordinator's summary would need to be replaced by "hardness of
shift-conjugate machines beyond the horizon". We have no reduction in
either direction. **This is the most informative open question in the
project for the purpose of locating the wall.**

## 7. What was not hard, and why

- Finite widths, short loops, certificates to $k=49$: finite objects.
- Existence of a positive loop at every width: a loop is the residue of
  a rational cycle, with periodic digits; it is a statement up to the
  horizon.
- The reduction from walks to integer cycles: polynomial identities.
- The alternative five-state map $U$ converges `[Lean]`: after $n-1$
  ticks every odd-indexed bit is zero and pairs of ticks reduce to Gray
  code. There is no carry, hence nothing beyond the horizon.
- Two-state machines and 4,137 of 4,176 three-state tables: a weight or
  width certificate exists, which is a finite-state object.

In each case the proof never needs a digit of $3^{s}x$ above the input.

## 8. Ledger

**Proved** (by the cited source; **new** marks this note):
Proposition 1 (collected). Lemma 2. Lemma 3 (**new**). Lemma 4 and
Corollary 5 (**new** as stated). The equivalences of 2.1. The barriers of
2.2 with tags as listed; the Sign barrier is **new** as a stated barrier.
Propositions 6 to 9 (7, and the Collatz row of 9, **new**). Proposition
10. The logical forms of 5.1.

**Conjectured** (precise statements, no proof):

- *C1, rarity.* $N(8^m,m+k)\le2^{m-ck}$ for $1\le k\le\delta m$
  (`specialist-question.md`).
- *C2, collisions.* $\rho^\pm_N(x)\le\rho^\pm$ for $N\ge ck$, uniformly
  in $k$, with $1/\rho^++1/\rho^->1$ (`switch-syracuse.md`).
- *C3, $M(9/8)$ and $M(3/2)$.* Every positive orbit of
  $\lceil9w/8\rceil$ meets $1\bmod8$; every positive orbit of
  $\lceil3g/2\rceil$ meets $3\bmod4$. `[computed]` The first holds below
  $8^8$ with longest life 114 (`ladder.py`); the second below 20000 with
  longest life 41 (check 5).
- *C4.* The cycle theorem for $H_k$ at every $k\ge5$.
- *C5.* Copy-flip cycles on every finite input.

**Heuristic** (no precise statement is claimed): the random models; the
supercritical and subcritical labels of 5.2; the comparison with digit
problems in 5.3; the two-signature table of Section 6 as a
classification; the claim that a proof must have every property listed
at the end of 2.2 simultaneously (each is proved separately, for its own
class of arguments).

**Cited from memory and to be checked before publication:** Mahler's
$X^{0.7}$ bound; Baker's bound in the stated form; the Terras and
Everett attribution; Erdős's ternary digit question.

## 9. What this suggests

1. The claim worth publishing is not an equivalence. It is the
   combination: Proposition 1 (exact up to the horizon), Lemma 2
   (digits beyond it), the barrier table, and Proposition 9 (one count,
   three problems, same gap).
2. The one place where a new theorem looks reachable and would move the
   wall is the collision hypothesis, because it is an average, it is
   $\Pi^0_1$, and it has a constant factor of room. It needs a
   second-moment bound for Syracuse-type sums, not a pointwise one.
3. Copy-flip is the control experiment for whether the wall is
   arithmetic.
