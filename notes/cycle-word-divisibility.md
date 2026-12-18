# Independent constraints in the ordinary Collatz cycle test

Two coprime factors of the **complete cycle denominator** can compare two independently supplied strings of arbitrary equal length. One factor tests whether the strings are equal. The other tests whether every symbol of one is the negative of its partner. Both tests use the numerator of the same ordinary Collatz parity word. Their joint success in this construction gives the cycle $1\to2\to1$. [Lean comparison theorem](../lean/CollatzCycleComparators.lean) · [Lean independence theorem](../lean/CollatzCycleSyndromes.lean)

## Splitting the cycle equation

Use the shortcut map, with a 1 for an odd input and a 0 for an even input. Read bits in time order. A word $u$ of length $k$ containing $s$ ones sends $n$ to $(3^s n+A_u)/2^k$ when the parities agree. For a nonempty word the positive cycle test asks whether $2^k-3^s>0$ divides $A_u$ and whether the quotient is positive. A quotient greater than 2 would give a nontrivial cycle. The equation itself forces the proposed parities. The cycle formula goes back to Böhm and Sontacchi; Lagarias gives the corresponding rational-cycle characterization. [Böhm and Sontacchi (1978)](https://www.bdim.eu/item?id=RLINA_1978_8_64_3_260_0) · [Lagarias (1990)](https://doi.org/10.4064/aa-56-1-33-53) · [Lean cycle criterion](../lean/CollatzCycleWords.lean)

Choose two halves $u,v$ of the same nonzero length $k$ and the same odd count $s$, with $P=2^k>Q=3^s$. For their concatenation the numerator is $N=Q A_u+P A_v$ and the denominator is $(P-Q)(P+Q)$. Both factors are odd, and a common divisor would divide both $2P$ and $2Q$, so they are coprime. Reducing the numerator modulo each factor gives

$$
P-Q\mid N\quad\Longleftrightarrow\quad P-Q\mid A_u+A_v,
\qquad
P+Q\mid N\quad\Longleftrightarrow\quad A_u\equiv A_v\pmod{P+Q}.
$$

Passing both is equivalent to passing the full divisibility test. The additional question was whether *actual parity words* could make these outcomes independently controllable. [Lean factorization and individual factor tests](../lean/CollatzCycleSplit.lean)

## Three blocks that implement the comparisons

| Symbol | Parity block | Offset $A$ |
| --- | --- | ---: |
| $-$ | `1111100000` | 211 |
| $0$ | `1010101010` | 781 |
| $+$ | `1100001110` | 1351 |

Encode each symbol by its ten parity bits. All three blocks have five odd steps, share $P_0=1024$, $Q_0=243$, and have offsets $781-570$, $781$, $781+570$. Let $U,V$ be independently chosen strings of $m>0$ symbols. Put $P=1024^m$, $Q=243^m$, and let $N$ be the numerator of their encoded concatenation. A minus sign before a string exchanges $+$ and $-$ at every position and fixes zero. Then

$$
(P-Q)\mid N\quad\Longleftrightarrow\quad U=-V,
\qquad
(P+Q)\mid N\quad\Longleftrightarrow\quad U=V.
$$

Here is the reason the congruences determine *whole strings*. Write $A(U)$ for the offset of one encoded half and $D=P-Q$. The symmetric block offsets give $A(U)+A(-U)=2D$. Every such offset is odd and lies strictly between 0 and $2D$. Therefore $D\mid A(U)+A(V)$ forces the sum to equal $2D$, the only even multiple in the possible range. Two offsets congruent modulo the larger odd number $P+Q$ must coincide, since their difference is even and has absolute value less than $2(P+Q)$. Finally, offsets determine the strings uniquely at fixed length. The first block’s offset is 3, 5 or 7 modulo 8, multiplied by the known odd factor $243^{m-1}$; after recovering it the same argument recovers the tail. [Lean proof from parity bits through both comparisons](../lean/CollatzCycleComparators.lean)

At $m=1$ the complete denominator is $781\cdot1267=989527$. These are remainders of the **full** numerator.

| First half | Second half | $N\bmod 781$ | $N\bmod1267$ |
| --- | --- | ---: | ---: |
| $0$ | $0$ | 0 | 0 |
| $+$ | $-$ | 0 | 814 |
| $+$ | $+$ | 546 | 0 |
| $+$ | $0$ | 273 | 407 |

The two comparisons can be prescribed independently even position by position. Interpret the symbols as residues $-1,0,1$ modulo 3. Given the desired sum $S$ and difference $E$, the unique inputs at each position are $U=-(S+E)$, $V=E-S$ modulo 3. Thus one factor checks that the *entire* chosen $S$ stream is zero, the other that the entire chosen $E$ stream is zero. No comparison of strings is needed to build either block once its input symbol is supplied. Under uniform independent inputs, each test passes on $3^m$ of $9^m$ pairs and both pass on exactly one. Their pass probabilities therefore multiply exactly. Lean verifies the bijection and divisor equivalences; this probability statement follows by counting. [Lean local inverse and arbitrary-stream theorem](../lean/CollatzCycleSyndromes.lean)

The only joint success has every input symbol zero. Its parity word is a repetition of `10` and its starting value is 1. A direct replay of the offset recurrence checked all input pairs at lengths $m=1$ through $5$, including all 59,049 pairs at $m=5$. [Lean joint acceptance and actual starting seed](../lean/CollatzCycleComparators.lean)

## Choosing the moduli instead

There is a second construction for prescribed coprime positive $a,b$ with $\gcd(ab,6)=1$. Given arbitrary binary inputs $x,y$, it builds one word whose full denominator is a multiple of $ab$. Its numerator is divisible by $a$ exactly when the number of ones in $x$ is divisible by $a$, and divisible by $b$ exactly when the number of ones in $y$ is divisible by $b$. A slot size at most $(ab)^2$ works for all inputs. The word uses `10` and `01` cells at positions of equal modular weight. The rest of the denominator still has to divide. In fact a mixture of the two cells never passes the complete test. This distinguishes choosing arbitrary moduli from controlling *every* factor. [Lean arbitrary-moduli theorem](../lean/CollatzCycleModuli.lean) · [Lean two-cell classification](../lean/CollatzCycleHull.lean)

## A second coordinate over the Gaussian integers

John A. Joseph's 1998 extension preserves the ordinary shortcut map on the real integer axis. For $z=a+bi$ put $r=(a\bmod2)+i(b\bmod2)$, with each remainder 0 or 1. If $r=0$, take $F(z)=z/2$. Otherwise take $F(z)=(3z+r)/2$. Gina Kucinski's 2000 preprint gives a complete list of the 77 Gaussian integer cycles of period at most 400 and proves there are no periodic points in the open quadrants where the coordinates have opposite signs. Those quadrants are forward invariant. Every orbit there escapes every bounded disk, since a disk contains only finitely many lattice points and a repeated point would be periodic. [Joseph, Definition 1 and Theorem A](https://www.fq.math.ca/Scanned/36-4/joseph.pdf) · [Kucinski, Theorems 3–4 and Table 1](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=3)

Kucinski also proved that any cycle missing from her table must contain at least 231 steps at which one or both coordinates are odd and at least 132 steps at which both are even. Her discussion explains why testing candidate parity words individually becomes difficult as the number of odd-coordinate steps increases. [Kucinski, Corollary 5 and discussion](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=11)

Later work followed several directions. At the 1999 international Collatz conference in Eichstätt, Kenneth Monks reported a construction with Joseph of a function analytic on the whole complex plane that agrees with this map at every Gaussian integer. Walter Carnielli (2016) included Joseph's map as the divisor-2 case of a family and proposed in Conjecture 4.2 both eventual periodicity for every Gaussian seed and finiteness of the number of cycles. The row below gives a counterexample to eventual periodicity at divisor 2. Whether there are only finitely many Gaussian cycles is a separate question. Steffen Kionke (2015 preprint, 2017 journal issue) explicitly compared Kucinski's quadrant result with an example of his geometric criterion for divergence of higher-dimensional Collatz maps. [Monks, 1999 conference slides, §5.1](https://monks.scranton.edu/files/talks/GermanySlides.pdf#page=10) · [Carnielli, §4](https://www.sa-logic.org/sajl-v2-i2/03-Carnielli-SAJL.pdf#page=9) · [Kionke, Example 2 and Proposition 1](https://arxiv.org/pdf/1511.05893#page=4)

**What finite bits see.** On the row $n-i$, for positive $n$, the imaginary coordinate stays at $-1$ while the real part grows by $n\mapsto\lceil3n/2\rceil$. For example, $1-i\to2-i\to3-i\to5-i\to8-i\to12-i$. The real part strictly increases at every step. More generally, start at $n-2^ki$ and let $s_j$ count the odd inputs in the first $j$ ordinary steps from $n$. For $0\le j\le k$ direct induction gives

$$
F^j(n-2^ki)=T^j(n)-2^{k-j}3^{s_j}i.
$$

While $j<k$ the imaginary coefficient is even, so the real coordinate chooses exactly its usual branch, and the imaginary coefficient is halved or multiplied by $3/2$ accordingly. The Gaussian orbit eventually escapes even when $n=1$. Agreement for any prescribed number of steps therefore coexists with opposite long-run behavior. The two initial values agree modulo $2^k$ in the Gaussian integers.

**When the second coordinate contributes arithmetic.** Consider a proposed ordinary positive cycle word of length $k$ with odd positions $j_1<\cdots<j_s$ indexed from zero. Put $D=2^k-3^s>0$ and $c_h=2^{j_h}3^{s-h}$. If $x=\sum_h c_h/D$ is integral, one lift is the Gaussian cycle on the real axis, and another lies on the diagonal $x+ix$. To obtain a lift with the same real trajectory and initial imaginary coordinate strictly between $0$ and $x$, one needs exactly a **nonempty proper subset** $J$ with $D\mid\sum_{h\in J}c_h$. At each ordinary odd step give the Gaussian correction an imaginary part 1 precisely for $h\in J$. Its fixed imaginary coordinate is $y=\sum_{h\in J}c_h/D$. If the quotient is integral, the prescribed branches follow: reducing the affine equation modulo 2 gives the first bit in each coordinate, and the same argument applies after advancing a step and rotating the word. Conversely, at a positive even real input the imaginary part must be even to preserve the real trajectory. At an odd input it supplies exactly one of the two correction choices. Positivity of all weights gives the two strict inequalities precisely for the stated subsets.

The lift criterion gives a concrete question about how the Gaussian extension could constrain a real cycle. We have no proof that an exceptional real cycle must admit a proper lift, and off-axis Gaussian cycles do exist. A separate number-ring preprint by Siegel and O'Dwyer reports a theorem for a broader family that recovers Tao's almost-boundedness result for ordinary Collatz. That concerns almost all starting values in logarithmic density. [Siegel and O'Dwyer, 2026 preprint](https://arxiv.org/abs/2609.33018) · [Tao's published theorem](https://doi.org/10.1017/fmp.2022.8)

## What this says about PA independence

For any **fixed finite collection** of blocks whose individual affine slopes $Q_i/P_i$ are all strictly below one, choose an integer $B$ with $A_i\le (P_i-Q_i)B$ for each block. Above $B$ every legal block strictly decreases the state, and no legal block can leave $[0,B]$ from below. Every closed orbit therefore has its block-boundary states in that finite interval. Each block acts as a partial function there. A word closes at a nontrivial seed exactly when the composed partial function fixes some state above 2. There are only finitely many such partial functions, so the full cycle test over this collection is recognized by a finite automaton. For the three ten-bit blocks, $B=2$ suffices. [Lean bounded-state and nontrivial-cycle theorems](../lean/CollatzCycleHull.lean)

This gives a decision point for a proposed PA consistency reduction. Comparing two independent streams is possible. Using a fixed collection of strictly contracting blocks to generate a nontrivial cycle from a purported contradiction has a separate obstacle: for a concrete collection the existence of *any* such cycle is already a finite graph check. If the check excludes every nontrivial cycle in the collection, its result and the elementary bound can be proved in PA. A PA proof of the proposed reduction, including that its output uses this collection, would then give PA a proof of its own consistency. This last implication is a metamathematical argument, not a formalization of PA in Lean. It leaves constructions with expanding blocks or unbounded block families open. [Gödel’s second incompleteness theorem](https://plato.stanford.edu/entries/goedel-incompleteness/)
