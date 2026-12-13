# Independent constraints in the ordinary Collatz cycle test

Two coprime factors of the **complete cycle denominator** can compare two independently supplied strings of arbitrary equal length. One factor tests whether the strings are equal. The other tests whether every symbol of one is the negative of its partner. Both tests use the numerator of the same ordinary Collatz parity word. Their joint success in this construction gives the cycle $1\to2\to1$. [Lean comparison theorem](../CollatzCycleComparators.lean) · [Lean independence theorem](../CollatzCycleSyndromes.lean)

## Splitting the cycle equation

Use the shortcut map, with a 1 for an odd input and a 0 for an even input. Read bits in time order. A word $u$ of length $k$ containing $s$ ones sends $n$ to $(3^s n+A_u)/2^k$ when the parities agree. For a nonempty word the positive cycle test asks whether $2^k-3^s>0$ divides $A_u$ and whether the quotient is positive. A quotient greater than 2 would give a nontrivial cycle. The equation itself forces the proposed parities. The cycle formula goes back to Böhm and Sontacchi; Lagarias gives the corresponding rational-cycle characterization. [Böhm and Sontacchi (1978)](https://www.bdim.eu/item?id=RLINA_1978_8_64_3_260_0) · [Lagarias (1990)](https://doi.org/10.4064/aa-56-1-33-53) · [Lean cycle criterion](../CollatzCycleWords.lean)

Choose two halves $u,v$ of the same nonzero length $k$ and the same odd count $s$, with $P=2^k>Q=3^s$. For their concatenation the numerator is $N=Q A_u+P A_v$ and the denominator is $(P-Q)(P+Q)$. Both factors are odd, and a common divisor would divide both $2P$ and $2Q$, so they are coprime. Reducing the numerator modulo each factor gives

$$
P-Q\mid N\quad\Longleftrightarrow\quad P-Q\mid A_u+A_v,
\qquad
P+Q\mid N\quad\Longleftrightarrow\quad A_u\equiv A_v\pmod{P+Q}.
$$

Passing both is equivalent to passing the full divisibility test. The additional question was whether *actual parity words* could make these outcomes independently controllable. [Lean factorization and individual factor tests](../CollatzCycleSplit.lean)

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

Here is the reason the congruences determine *whole strings*. Write $A(U)$ for the offset of one encoded half and $D=P-Q$. The symmetric block offsets give $A(U)+A(-U)=2D$. Every such offset is odd and lies strictly between 0 and $2D$. Therefore $D\mid A(U)+A(V)$ forces the sum to equal $2D$, the only even multiple in the possible range. Two offsets congruent modulo the larger odd number $P+Q$ must coincide, since their difference is even and has absolute value less than $2(P+Q)$. Finally, offsets determine the strings uniquely at fixed length. The first block’s offset is 3, 5 or 7 modulo 8, multiplied by the known odd factor $243^{m-1}$; after recovering it the same argument recovers the tail. [Lean proof from parity bits through both comparisons](../CollatzCycleComparators.lean)

At $m=1$ the complete denominator is $781\cdot1267=989527$. These are remainders of the **full** numerator.

| First half | Second half | $N\bmod 781$ | $N\bmod1267$ |
| --- | --- | ---: | ---: |
| $0$ | $0$ | 0 | 0 |
| $+$ | $-$ | 0 | 814 |
| $+$ | $+$ | 546 | 0 |
| $+$ | $0$ | 273 | 407 |

The two comparisons can be prescribed independently even position by position. Interpret the symbols as residues $-1,0,1$ modulo 3. Given the desired sum $S$ and difference $E$, the unique inputs at each position are $U=-(S+E)$, $V=E-S$ modulo 3. Thus one factor checks that the *entire* chosen $S$ stream is zero, the other that the entire chosen $E$ stream is zero. No comparison of strings is needed to build either block once its input symbol is supplied. Under uniform independent inputs, each test passes on $3^m$ of $9^m$ pairs and both pass on exactly one. Their pass probabilities therefore multiply exactly. Lean verifies the bijection and divisor equivalences; this probability statement follows by counting. [Lean local inverse and arbitrary-stream theorem](../CollatzCycleSyndromes.lean)

The only joint success has every input symbol zero. Its parity word is a repetition of `10` and its starting value is 1. A direct replay of the offset recurrence checked all input pairs at lengths $m=1$ through $5$, including all 59,049 pairs at $m=5$. [Lean joint acceptance and actual starting seed](../CollatzCycleComparators.lean)

## Choosing the moduli instead

There is a second construction for prescribed coprime positive $a,b$ with $\gcd(ab,6)=1$. Given arbitrary binary inputs $x,y$, it builds one word whose full denominator is a multiple of $ab$. Its numerator is divisible by $a$ exactly when the number of ones in $x$ is divisible by $a$, and divisible by $b$ exactly when the number of ones in $y$ is divisible by $b$. A slot size at most $(ab)^2$ works for all inputs. The word uses `10` and `01` cells at positions of equal modular weight. The rest of the denominator still has to divide. In fact a mixture of the two cells never passes the complete test. This distinguishes choosing arbitrary moduli from controlling *every* factor. [Lean arbitrary-moduli theorem](../CollatzCycleModuli.lean) · [Lean two-cell classification](../CollatzCycleHull.lean)

## What this says about PA independence

For any **fixed finite collection** of blocks whose individual affine slopes $Q_i/P_i$ are all strictly below one, choose an integer $B$ with $A_i\le (P_i-Q_i)B$ for each block. Above $B$ every legal block strictly decreases the state, and no legal block can leave $[0,B]$ from below. Every closed orbit therefore has its block-boundary states in that finite interval. Each block acts as a partial function there. A word closes at a nontrivial seed exactly when the composed partial function fixes some state above 2. There are only finitely many such partial functions, so the full cycle test over this collection is recognized by a finite automaton. For the three ten-bit blocks, $B=2$ suffices. [Lean bounded-state and nontrivial-cycle theorems](../CollatzCycleHull.lean)

This gives a decision point for a proposed PA consistency reduction. Comparing two independent streams is possible. Using a fixed collection of strictly contracting blocks to generate a nontrivial cycle from a purported contradiction has a separate obstacle: for a concrete collection the existence of *any* such cycle is already a finite graph check. If the check excludes every nontrivial cycle in the collection, its result and the elementary bound can be proved in PA. A PA proof of the proposed reduction, including that its output uses this collection, would then give PA a proof of its own consistency. This last implication is a metamathematical argument, not a formalization of PA in Lean. It leaves constructions with expanding blocks or unbounded block families open. [Gödel’s second incompleteness theorem](https://plato.stanford.edu/entries/goedel-incompleteness/)
