# Growing families of smaller Collatz companions

Fix a ternary remainder $r\in\{0,1,2\}$. Write $D=59049=3^{10}$, $\Delta=9842+19683r$, and $x=Db-1$. After their initial ten shortcuts, the original seed $511+1024(3b+r)$ and the companion seeds $1024(b+j)-1$ stand at $y=x+\Delta$ and $x+Dj$, respectively. The shortcut map is $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. A *balanced merger* occurs when two paths have the same state after the same number of shortcuts and have used the same number of odd shortcuts since the comparison started. [Initial comparison and two-companion obstruction](density-of-the-exact-nine-class.md#why-two-fixed-companions-still-share-a-failure)

Let $J=\lfloor\log_2 H\rfloor$. Let $F_r(H)$ be the fraction of $b$ modulo $2^H$ for which none of $0\le j\le J$ witnesses a balanced merger with $y$ by shortcut $H$, counting from the post-prefix states. The following is a paper deduction from Tao's published renewal estimate and the standard-map single-shift synchronization estimate. The extra mixing step retains the exact duration of a parity word while varying ten ternary digits of its offset. We derive the fixed-ten estimate directly from Tao's Proposition 7.3. A stronger version is already stated in the rStation literature. [Fixed-depth derivation and prior work](fixed-depth-syracuse-mixing.md) · [Single-shift theorem and audit](../paper/synchronization-audit/README.md)

**Full-period merger bound.** For every fixed $A>0$ and all sufficiently large $H$,
$$
 F_r(H)\ \le\ \frac{C_A}{\sqrt H\,(\log\log H)^A}.
$$
The constants work for all three remainders. The two fixed companions $j=0,1$ have joint failure of order $H^{-1/2}$. Thus the growing choice gives a factor tending to zero. The estimate allows the exponent of $H$ to remain $-1/2$. To realize a full period with positive smaller seeds, take $2b>J$, for example. Balanced merger status is periodic: adding $2^H$ to both starts preserves their first $H$ parities, and at any common time $h\le H$ with equal odd counts the two states receive the same increment. Multiplication by the odd number $D$ permutes the residues. Hence we may work with a uniformly random binary integer in the sense that all strings of $h$ low bits have probability $2^{-h}$.

**A concrete merger.** Take $H=64$, $b=102$, $r=1$. The original seed is $314879$. The first two candidates miss the balanced deadline. Choosing $j=5$ instead gives the smaller seed $109567$. After the prescribed ten shortcuts the two states are $6052522$ and $6318242$. After 63 further shortcuts they both stand at 425, each having taken 31 odd shortcuts since the comparison began. The original ten-step prefixes used nine and ten odd shortcuts respectively. Thus the two seeds share their future even though their total ordinary step counts to the meeting differ by one. [Lean certificate](../lean/CollatzGrowingCompanions.lean)

A related paper uses parity words of equal length and odd count to find a nearby coalescing start by selecting an extreme numerator. Our list requires the displacement to land in one particular nonzero class modulo $3^{10}$ as well as lie on the prescribed side. This is the reason for retaining ten additional ternary digits below. [Earlier unrestricted sibling construction, Lemma 3 and the stopped-prefix count](https://rstation.ai/problems/collatz/papers/124/v1)

## 1. Matching two words of equal duration

Write $y=2^e u$ with $u$ odd. The infinite binary input $y=0$ has measure zero. Starting at $u$, take $p$ transitions from one odd state to the next. If the odd state is $v$, record $a=\nu_2(3v+1)\ge1$ and advance to the next odd state. This takes $a$ shortcuts, exactly one of them odd. On a uniform odd binary input the recorded $a_i$ are independent and $\Pr(a_i=k)=2^{-k}$. Indeed, specifying $k$ fixes one of the $2^k$ possible lifts of the low odd bit, and the next odd state runs through all odd binary integers with odd slope as the unrestricted bits vary. This also applies after conditioning on $e$. [Tao, Proposition 1.9 and its Haar-measure explanation](https://doi.org/10.1017/fmp.2022.8)

For a chronological word $w=(a_1,\ldots,a_p)$ of total $s$, the odd endpoint $v$ satisfies
$$
2^s v=3^p u+C(w),\qquad C(w)=\sum_{i=1}^p3^{p-i}2^{a_1+\cdots+a_{i-1}}.
$$
Every word with total $s$ has mass $2^{-s}$. Its real offset $B=C/2^s$ also makes sense modulo any power of 3 because $2^s$ is invertible there.

Suppose a second word $w'$ of the same length and total has numerator $C'$ with
$$
 C'<C,\qquad C'\equiv C+3^p 2^{-e}\Delta\pmod{3^{p+10}}. \tag{1}
$$
Then $u'=u+(C-C')/3^p$ is odd and integral for integer inputs. It follows $w'$ exactly and ends at the same $v$. To see exactness, run the inverses $(2^{a_i'}v-1)/3$ in reverse order. The identity $2^s v=3^p u'+C'$ gives divisibility by 3 for the last inverse by reduction modulo 3 and cancellation of the power of 2 from the first $p-1$ letters. Its quotient is odd. Removing this last letter leaves the same identity for the shorter word, so induction proves exactness. Positive integer endpoints give positive odd inverse states; the argument also works in the binary integers by the same affine word identities. Now $2^e u'=x+Dj$ with
$$
 j=(\Delta+2^e(C-C')/3^p)/D>0 .
$$
Thus both paths coalesce after $e+s$ shortcuts with $p$ odd steps. The ordering in (1) makes this a companion on the requested side.

## 2. Finding the smaller numerator

Fix any $L>0$. We show that, outside a set of mass $O_L(p^{-L})$, all of $e\le p$, $1.8p\le s\le4p$ and (1) hold. The tails for $e$ and $s$ are exponentially small by the geometric law and the exponential moment bound for sums of independent geometric variables.

**Real localization.** Read the independent letters in reverse order. Then $B=\sum_{i=1}^p3^{i-1}2^{-S_i}$ with $S_i$ the sum of the first $i$ reversed letters. Put $l=\lfloor p/2\rfloor$, let $B_l$ use only the first $l$ letters, and write $B=B_l+3^l2^{-S_l}B_{p-l}'$, where the last variable is independent. Since $\mathbb E 2^{-a_i}=1/3$, we have $\mathbb E B_{p-l}'=(p-l)/3$. Except with exponentially small probability $S_l\ge1.8l$. On that event $3^l2^{-S_l}\le(3/2^{1.8})^l$. Markov's inequality gives $0\le B-B_l\le\eta$, outside a set of exponentially small mass, for any fixed polynomial choice such as $\eta=p^{-L-3}$. Record the bin $h=\lfloor B_l/\eta\rfloor$. On retained words, $h\eta\le B<(h+2)\eta$.

**Ternary mixing with the bin and clock retained.** Set $q=p+10$ and let $P$ be the joint mass table of $(s,h,B\bmod 3^q)$. Let $U$ average the last coordinate over the $D=3^{10}$ residues having the same reduction modulo $3^p$, keeping $s,h$ fixed. Then $\|P-UP\|_1=O_M(p^{-M})$ for every fixed $M>0$. To apply the [fixed-ten mixing estimate](fixed-depth-syracuse-mixing.md), condition on the entire first $l$ reversed letters, which fixes $h,B_l,S_l$. Apply (1) of the fixed-depth derivation to the remaining $N=p-l$ independent letters at observation depth $N+10$ and averaging level $N$. The total duration is retained by the theorem. Adding $S_l$ to the duration and applying $z\mapsto B_l+3^l2^{-S_l}z$ to the offset transports uniform averaging above level $N$ to averaging above level $p$. Averaging over the first $l$ letters cannot increase the summed error. This is where the extra ten ternary digits and retention of the exact duration are used.

Restrict $P$ to words with $1.8p\le s\le4p$ and $B-B_l\le\eta$, forming a subprobability table $P_g$. Deleting mass $\varepsilon$ increases $\|P_g-UP_g\|_1$ by at most $2\varepsilon$, since $U$ contracts this norm. Thus the same arbitrary polynomial bound holds for the good table.

**Selecting a witness on the correct side.** For fixed $s,h$ and coarse residue $a=B\bmod3^p$, call the cell complete if all its $D$ residues modulo $3^q$ occur among good words. An incomplete cell of total mass $v$ contributes at least $v/D$ to $\|P_g-UP_g\|_1$ just from a missing residue. Incomplete cells therefore carry $O_M(Dp^{-M})$ mass. For each $(s,a)$ having any complete cell, select its *least* complete bin index $h_0$. A word in a complete bin $h\ge h_0+2$ has $B\ge(h_0+2)\eta$. Every word in the selected bin has $B'<(h_0+2)\eta$. All $D$ colors are available there, so take the color with $B'\equiv B+3^p2^{-s-e}\Delta\pmod{3^q}$. Multiplication by $2^s$ yields (1).

It remains to bound the mass in the first two bins $h_0,h_0+1$, despite the dependence of their location on $(s,a)$. At fixed total $s$, the integer numerators $C$ are distinct across words. In fact $C-3^{p-1}$ is $2^{a_1}$ times the odd numerator of the remaining word when $p\ge2$. Its two-adic valuation recovers $a_1$, induction recovers all but the last letter, and $s$ recovers that last letter. In the two bins, $C/2^s$ belongs to an interval of length $3\eta$, and $C\equiv 2^s a\pmod{3^p}$. Thus at most $1+3\eta 2^s/3^p$ words qualify for each $(s,a)$. Summing their masses $2^{-s}$ over at most $3^p$ residues and the central totals costs
$$
 O\!\left(p\eta+p(3/2^{1.8})^p\right).
$$
Combining this estimate with incomplete cells and the geometric tails proves the asserted exception bound. The construction works for each $e\le p$, uniformly in the desired fine residue.

## 3. Extending the early cover to horizon \(H\)

Take $p=\lfloor(\log_2 J)/8\rfloor$ and $t=5p+1$. On the good event $e+s\le5p$. Since $a_i\ge1$, the formula for the reversed sum gives $0<B\le(3/2)^p-1$. Hence $2^e(C-C')/3^p<2^{e+s-p}\le2^{4p}$, which yields $0<j\le J$ for large $H$. Let $E$ be the event that no available companion has achieved a balanced merger by $t$. It depends only on the low $t$ bits and is contained in the exceptional set of Section 2. Consequently $\Pr(E)=O_L(p^{-L})$ for every fixed $L>0$.

There is a deterministic fallback among the same companions. Choose $0\le j_*<2^t$ with $Dj_*\equiv\Delta\pmod{2^t}$. This is possible since $D$ is odd, and $2^t\le J$ for large $H$. The starts $x+Dj_*$ and $y$ share the first $t$ parity decisions on every cylinder. If they used $v$ odd shortcuts, their displacement at time $t$ is
$$
 c=3^v(Dj_*-\Delta)/2^t,\qquad 0<|c|\le D3^t.
$$
The displacement is nonzero since $0<\Delta<D$. Conditional on this particular $t$-bit cylinder, the endpoint of the target is uniform in the remaining binary bits, by the affine lifting formula with odd multiplier $3^v$. The chance that this pair remains unmerged for $H-t$ further steps is at most $C\sqrt{(1+\log(2+|c|))/(H-t+1)}=O(\sqrt{p/H})$ by Theorem 13.19. The bound is uniform on the cylinders making up $E$. Multiplication by $\Pr(E)$ is therefore valid without any independence assumption. Choosing $L>A+1$ proves the full-period bound.

**How slowly may the list grow?** Let $F_r(H,J)$ count misses with offsets $0$ through $J$. The proof uses $J$ only to choose $p$ and to fit the early witnesses and the fallback. For all sufficiently large $J\le\log_2 H$ it gives

$$\sqrt H\,F_r(H,J)\le C_A(\log J)^{-A}.$$

In particular any contiguous list $j=0,\ldots,J(H)$ with $J(H)\to\infty$ gives $o(H^{-1/2})$, however slowly the list grows. One may truncate a longer list at $\lfloor\log_2 H\rfloor$. For a fixed large $J$ the bound only controls the constant multiplying $H^{-1/2}$.

At the other extreme, let $J=\lfloor2^{cH}\rfloor$ with fixed $0<c\le1/2$. Then $p=\lfloor(\log_2 J)/8\rfloor$ grows proportionally to $H$, and $5p+1\le H$ eventually. Section 2 alone gives $F_r(H,J)=O_{A,c}(H^{-A})$ for every $A>0$ using Tao's estimate. This version needs no single-shift synchronization input. For example, every index in $2^H\le b<2^{H+1}$ still has $2b>J$, so every companion in the comparison is smaller than the original seed.

A miss here means a balanced merger has not yet been witnessed. The estimate concerns full binary periods. In fact 3583 reaches 1 while permanently missing every eligible smaller companion. Allowing larger companions changes the question for a fixed seed. [Pointwise examples, congruence obstruction and unrestricted indices](permanent-companion-misses.md)

## Numerical comparison

The table counts misses in 40,000 pseudorandom residues per row at $H=16384$. All candidate trajectories in a trial use the same starting residue. The three rows use the same draws. The two fixed candidates are $j=0,1$ and the fifteen are $j=0,\ldots,14$.

| Ternary remainder | Two candidates | Fifteen candidates |
| ---: | ---: | ---: |
| 0 | 3,079 (7.70%) | 236 (0.59%) |
| 1 | 3,098 (7.75%) | 257 (0.64%) |
| 2 | 3,115 (7.79%) | 237 (0.59%) |

The CSV also gives complete-period counts at $H=16,20,24,28,32$ and samples at nine larger horizons, including one-, four- and eight-candidate controls wherever available. These finite frequencies give no estimate of the asymptotic constants. The separate check enumerates the full $H=20$ period by single shortcuts and compares 180 arbitrary-precision paths with their accelerated endpoints and odd counts. [Counts](../claude/lenses/results/growing-companions.csv) · [C++17 source](../claude/lenses/growing_companions.cpp)

With the GMP development library installed, run these commands from the repository root. On Homebrew, add `-I"$(brew --prefix gmp)/include" -L"$(brew --prefix gmp)/lib"` to the compiler command.

```sh
c++ -O3 -std=c++17 claude/lenses/growing_companions.cpp -lgmpxx -lgmp -o /tmp/numlogic-guards
/tmp/numlogic-guards check
/tmp/numlogic-guards exact 16 20 24 28 32
/tmp/numlogic-guards sample 40000 20261213 64 128 256 512 1024 2048 4096 8192 16384
```
