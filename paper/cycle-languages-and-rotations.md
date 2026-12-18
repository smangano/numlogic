# Which parity-word machines could recognize a Collatz cycle?

Research note, December 12, 2026. Our [two independent divisibility tests](cycle-word-divisibility.md) can read two arbitrarily long strings, yet their joint success always gives the cycle through 1. Could a more expressive rule for assembling words change that outcome?

Formal-language theory gives a decision procedure even for certain grammars with a stack. Outside its scope, comparing starting positions on the same cycle supplies an arithmetic test sensitive to the order of the bits. We tried two filters on a family that mixes expanding and contracting blocks. The deductions below are paper proofs. Two exact Python checks accompany them.

## A decision procedure for a grammar that guarantees contraction

Write 1 for the odd shortcut step and 0 for halving, in time order. A word of length $K$ with $S$ ones has affine slope $3^S/2^K$. Call it *contracting* if that slope is less than 1. Its additive terms can still increase a small input.

**Theorem.** Given a context-free grammar for which every nonempty word is contracting, one can decide whether any of its words takes a positive integer on a nontrivial cycle back to itself. A context-free grammar can enforce nested dependencies, such as matching opening and closing symbols. Its prefixes and individual building blocks may expand.

1. **The grammar forces a uniform margin.** Discard the empty word. By effective Parikh theory the pairs $(K,S)$ form a computable finite union of sets $b+\sum_i n_i v_i$, with arbitrary nonnegative integers $n_i$. Put $g(K,S)=K\log 2-S\log 3$, using natural logarithms. Each base has $g>0$. A generator with $g<0$ could be repeated until the grammar accepted an expanding word. Equality would give $2^K=3^S$, impossible for any nonzero count vector. Thus every nonzero generator also has $g>0$. There are finitely many bases and generators, so every accepted word satisfies $g(K,S)\ge\delta K$ for a computable $\delta>0$. Comparing integer powers checks the contraction hypothesis from the same representation. [Esparza, Ganty, Kiefer and Luttenberger, constructive Parikh theorem (2011)](https://portal.fis.tum.de/en/publications/parikhs-theorem-a-simple-and-direct-automaton-construction/)

2. **A primitive integer cycle has a period bound.** On one primitive lap, meaning the first return to the starting value, let $x_1,\ldots,x_s$ be the odd states and $k$ the length. Multiplying the step ratios cancels the starting value and gives

   $$
   \frac{2^k}{3^s}=\prod_{j=1}^{s}\left(1+\frac{1}{3x_j}\right)
   \le \prod_{j=1}^{s}\left(1+\frac{1}{j}\right)=s+1.
   $$

   The odd states are distinct positive integers. Put them in increasing order to get $x_j\ge j$. Even if the grammar accepts only a multiple of a lap, the primitive lap has the same $g/k$. Hence $\delta k\le\log(s+1)\le\log(k+1)$. For an explicit cutoff, let $M$ be the greatest length of a nonzero base or generator. On each such vector, $2^K-3^S\ge1$ gives $g=-\log(1-(2^K-3^S)/2^K)\ge2^{-M}$. We can take $\delta=1/(M2^M)$. Since $\log(k+1)\le\sqrt{k}$, it suffices to test $k\le(M2^M)^2$. The empty language is decided immediately. The product identity is classical. A related harmonic estimate for distinct states also appears in an online working note. [Halbeisen and Hungerbühler (1997)](https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf) · [Working note, equation (9)](https://rstation.ai/problems/collatz/papers/31/v1)

3. **Recover the order of the bits.** Enumerate words up to that primitive length and apply the [exact integer cycle test](../lean/CollatzCycleWords.lean), retaining the primitive words of nontrivial positive cycles at every starting position. For each retained word $u$, test whether the original grammar accepts a word in $u^+$, the regular language of its positive powers. Intersection with a regular language preserves context-freeness, and emptiness is decidable. This last step handles grammars that accept two laps but reject one.

**Consequence for the original machine intuition.** Let $C$ contain *all* nonempty parity words that take some positive integer back to itself. The following are equivalent.

- $C$ is context-free.
- $C$ is regular, meaning that a finite automaton recognizes it.
- There are finitely many positive Collatz cycles.

Every word in $C$ contracts by the product identity. A context-free description would therefore bound every primitive lap. Conversely, finitely many cycles give a finite union of the powers of their rotated words, a regular language. The difficult step would be to supply such a grammar or prove one exists. Finiteness would still allow an exceptional cycle and an unbounded trajectory. We found no source stating this exact grammar criterion. Its ingredients precede this investigation.

### A numerical limit for a machine reading one bit at a time

**If a nondeterministic finite automaton accepts only contracting nonempty words**, it needs at least **114,208,327,604 states** to accept even one return word of a nontrivial positive integer cycle. The states belong to a machine that reads successive parity decisions. The Boolean circuit that computes the next Collatz value from an integer written in binary performs a different task.

- Let $X=2^{71}$. Published computational verification ensures that a nontrivial positive cycle has all its elements above $X$. The product identity puts its odd density $S/K$ between $L=\log 2/\log(3+1/X)$ and $U=\log 2/\log 3$, with a strict upper endpoint. This is the density estimate underlying Eliahou's cycle-length method. [Bařina's verification, §7](https://link.springer.com/article/10.1007/s11227-025-07337-0) · [Eliahou's criterion in Halbeisen and Hungerbühler, §4.2](https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf#page=10)
- Decompose an accepting path into a simple accepting path and simple directed loops by repeatedly deleting a loop. Transitions read one bit. Every nonempty piece has length at most the number of states. The final simple path is itself accepted. Each deleted loop can be repeated arbitrarily along an accepting path, so its density is below $U$. The full density is a length-weighted average. At least one piece must have density in $[L,U)$.
- The fractions $6586818670/10439860591$ and $65470613321/103768467013$ enclose that interval and have cross-determinant 1. Adding their numerators and denominators gives $72057431991/114208327604$, which lies inside it. Every fraction strictly between such neighbors has denominator at least the sum of their denominators. This yields the state bound. Run `python3 -B experiments/CollatzCycleDensityBound.py` for the rational logarithm enclosures. The check uses Bařina's published range as input. [Numerical certificate](../experiments/CollatzCycleDensityBound.py)

The full language of contracting words is already beyond context-free. For instance, take $K=\lceil S\log_2 3\rceil$ as $S$ increases. The densities approach the irrational $U$ from below, contradicting the uniform margin. A grammar that offers expanding and contracting blocks freely can generate these near-critical counts for a separate arithmetic filter to examine. All three ten-bit blocks of our earlier comparison have density $1/2$.

## What cyclic order reveals when the counts are fixed

Take the chronological blocks $A=\mathtt{110}$, with map $(9x+5)/8$, and $B=\mathtt{10}$, with map $(3x+1)/4$. Every arrangement of 17 copies of $A$ and 7 of $B$ has 65 steps and 41 odd inputs. The denominator $D=2^{65}-3^{41}$ is the same for every arrangement. Only the numerator changes. For $F_w(x)=(3^S x+C_w)/2^K$, a rational cycle has seed $C_w/D$. An integer cycle requires $D$ to divide the numerator at **every rotation**, since changing the starting position preserves integrality. [Böhm and Sontacchi (1978)](https://www.bdim.eu/item?id=RLINA_1978_8_64_3_260_0) · [Knight, *Collatz high cycles do not exist*](https://doi.org/10.1016/j.disc.2025.114812)

**Example.** The words $AB$ and $BA$ have fixed points $23/5$ and $29/5$. Their numerators differ by 6. Interchanging adjacent $A,B$ inside a common prefix and suffix multiplies this difference only by $2^{\text{prefix length}}3^{\text{suffix odd count}}$. Thus if two rotations of an integer cycle differ by exactly this swap, $D\mid6$. For any mixed word in these two blocks, a positive cycle would have $D>0$ coprime to 6, forcing $D=1$. But $K\ge5$ and $2^K-3^S$ is 5 or 7 modulo 8. This excludes the entire class at any length. There is substantial overlap with earlier swap work, including explicit block commutators and two-swap analyses. [Fernández and Ibáñez, preprint, §5](https://arxiv.org/html/2607.24844v1#S5) · [rStation working paper on block swaps](https://rstation.ai/problems/collatz/papers/271) · [rStation working paper on shift mismatches](https://rstation.ai/problems/collatz/papers/218/v3)

**An exact test of two suggested filters.** There are $\binom{24}{7}/24=14{,}421$ cyclic block orders in the 65-step example. Each has 24 distinct rotations because 17 and 7 are coprime. The script visits all 65 steps, checks the parity and return of the integer numerator over the common denominator, and checks the fixed point again with a different starting block. [Reproduce with `python3 -B experiments/CollatzCycleRotationProbe.py`](../experiments/CollatzCycleRotationProbe.py)

| Observation | Cyclic orders |
| --- | ---: |
| Visits $20\bmod27$ somewhere inside a block | 14,421 |
| Visits $20\bmod27$ at a block boundary | 0 |
| Has a distinct block rotation differing in at most two positions | 189 |
| Has one differing in at most four positions, including the previous row | 722 |
| Has a positive integer fixed point | 0 |

Monks, Monks, Monks and Monks proved that every nontrivial positive cycle and every divergent positive orbit visits $20\bmod27$. Here the test accepts everything for a reason that holds at **all lengths**. In a cyclic word, $A$ followed by either block gives the four bits $\mathtt{1101}$. They send $x$ to $(27x+23)/16$, always $20\bmod27$ for any input whose denominator is prime to 3. Both block maps also send every such input to $1\bmod3$ at their boundary. Nearby block rotations, meanwhile, occur in only 722 of the 14,421 cases at distance at most four. Those distances count changed block labels and impose no adjacency condition. [Monks et al., Theorem 6.4](https://arxiv.org/pdf/1204.3904#page=22)

### A test using both the past and the future

Two distinct positions on an integer cycle can share a future and a past, but that agreement forces their values apart. Suppose their next $\ell$ parity bits agree and their preceding bits agree over a segment containing $r$ odd inputs. The shared future forces the two values to agree modulo $2^\ell$. The shared past forces agreement modulo $3^r$. Thus the absolute difference between the two integer values is at least $2^\ell3^r$. Long matching windows are most informative when they occur at nearly equal **heights** in the orbit. The binary and ternary congruences have precedents in the literature and in our earlier Lean work. [Stérin and Woods, Lemma 35](https://arxiv.org/pdf/2007.06979#page=18) · [Earlier aligned-pair windows](../lean/CollatzPairWindows.lean) · [Related short-gap CRT working paper](https://rstation.ai/problems/collatz/papers/8/v2)

**Follow-up.** The integer spacing bound now has a [Lean proof](../lean/CollatzCycleSpacing.lean). At unbounded lengths the test excludes a large class with controlled expansion. Other positive nonintegral rational cycles can meet every spacing requirement, even at the same counts and using the same blocks. [When the test succeeds](cycle-spacing-crowding.md) · [Why the test cannot cover all candidates](cycle-spacing-obstruction.md)

For a primitive circular word with no consecutive zeros, the maximal windows give the **exact** powers of 2 and 3 dividing the difference $C_i-C_j$ of the rotated numerators. Write $x_i=C_i/D$ and assume $D>0$ and both symbols occur, so $D$ is coprime to 6. After $\ell$ common future bits the next bits disagree, making the two numerators of opposite parity. Following the common word multiplies differences by an odd power product divided by $2^\ell$, so the original difference has exactly $\ell$ factors of 2. For the past, stop at the first unequal preceding bits. Just after a 1 the state is 2 modulo 3. Just after a 0 it is 1 modulo 3, because that 0 itself followed a 1. The difference just after this mismatch is therefore a unit modulo 3. Replaying the common suffix multiplies it by $3^r$ divided by a power of 2. This proves the exact count of factors of 3. It uses the circular no-consecutive-zeros hypothesis only for that last exactness assertion.

**Test on the 56 orders whose nearest block rotation changes ten positions.** At two block boundaries $i,j$, an integer cycle would require

$$
|C_i-C_j|\ \ge\ D\,2^\ell3^r .
$$

For **all 56**, at least one pair violated this inequality. We checked all 15,456 boundary pairs, reading both windows directly from the parity word. Every raw difference exceeded even $6D$. Thus a test using just the distance between the heights, or the automatic factor 6, failed on every example. Across the 56 orders, the largest of the per-order minima of $|C_i-C_j|/(2^\ell3^r)$ was $27{,}746{,}893{,}079{,}071$, against $D=420{,}491{,}770{,}248{,}316{,}829$. One pair attaining that minimum shares 15 future bits and eight past bits containing five ones. This is a test of the mechanism in a finite family of rational cycles. Cycles at this length were already excluded by established integer-cycle bounds. [Exact window and rotation check](../experiments/CollatzCycleRotationProbe.py)

## Where another proof attempt would earn its cost

**Look for a height bound conditional on matching windows.** In a group of $q$ integer-cycle positions sharing a specified pair of windows, the lowest and highest values must differ by at least $(q-1)2^\ell3^r$. The quantity to estimate from the block order is the actual spread of those heights. If it is smaller, the whole candidate is excluded. A useful positive result would prove such crowding in an infinite family with arbitrarily many switches and $K/S$ tending to $\log_2 3$ from above. A useful negative result would construct an infinite family of nonintegral rational cycles on which every pair respects the spacing bound. Either outcome would say more than checking further fixed lengths.

**Deprioritize a bounded number of repeated motifs.** A recent AI-authored manuscript already claims that a nontrivial positive cycle, read from its least odd element, cannot consist of at most 41 periodic pieces with at most 100 halvings in each period. Section 7.4 treats two repeated motifs of opposing slopes. Section 9 discloses that no human checked the mathematics. The overlap warrants verifying that manuscript before investing in the same family. The deductions above are independent of it. [Woods-directed preprint, Corollary 1.10 and §§7, 9](https://aixiv.online/html/2612.00005v1)

**For the older aligned-pair problem, an interval method has a specific obstruction.** A public Lean project gives certificates that force abstract carry paths in certain windows to become periodic. For our two windows at base $9/8$, take $e_n=1$ at the squares $4,9,16,\ldots$ and zero elsewhere. Put $t_n=\sum_{j\ge0}e_{n+j}(8/9)^j/9$ and $y_n=(8e_n+t_{n+1})/9$. The ones are isolated, so pairing successive summands gives $t_n\le9/17$. If $e_n=1$, then $t_{n+1}=(8/9)t_{n+2}\le8/17$. Thus $y_n$ always lies in $[0,1/17]$ or $[8/9,16/17]$, with no consecutive visits to the upper window. Yet its integer carry $9y_n-8y_{n+1}=8e_n-7e_{n+1}$ equals 8 precisely at the squares from 4 onward. It never becomes periodic. This rules out a proof based on eventual periodicity of *every abstract path* in these windows. To prove anything about Collatz one must use the further requirement that one ordinary integer seed realizes the path. [Our two windows](../MESSAGE_BOARD.md) · [Confinement Certificates, pinned Lean source](https://github.com/rwst/Confinement-Certificates/blob/e773310aa60d010038c3b1a02ee09dcaacce064d/Z32/BlockCert.lean#L518-L615)

**Keep the logical question precise.** Nieuwveld's 2026 preprint proves that existential questions in integer addition, order and the two valuation functions for bases 2 and 3 are decidable. The full first-order theory admits a known undecidability result. The ordinary cycle test includes divisibility of a word-dependent numerator by $2^K-3^S$. An encoding in either fragment requires a separate argument. Cadilhac, Chistikov and Zetzsche's published decision procedure for rational subsets of $BS(1,q)$ works with powers of one multiplicative base. Neither source supplies a reduction from PA consistency to ordinary Collatz. [Nieuwveld, theorem and scope](https://arxiv.org/html/2608.24410v1#S1) · [Cadilhac, Chistikov and Zetzsche, ICALP 2020, Dagstuhl](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2020.116)

The search compared the repository's cited sources with results from formal-language theory, combinatorics on words, Diophantine approximation and affine reachability. It included TU Munich's publication archive, ETH Zürich's author archive, Dagstuhl's DROPS proceedings, aiXiv, rStation and a GitHub Lean project, alongside journal sites and arXiv. The search establishes no claim of priority for these deductions.

## A rational approximation test for substitution words

For the aligned-pair rule $8w_{j+1}=9w_j+e_j$, with $e_j\in\{0,1\}$, iterating backwards yields

$$
\sum_{j\ge0} e_j(8/9)^j=-9w_0 \qquad\text{in }\mathbb Q_2 .
$$

The remainder after $N$ terms is $-9(8/9)^N w_N$. Its 2-adic absolute value tends to zero if the states are integers. Thus an irrational value of the digit series rules out the proposed schedule. For example, this test excludes the Thue–Morse word $01101001\ldots$, any word with that tail after a finite prefix, and schedules formed by replacing its two symbols with any two distinct binary blocks of equal positive length. This is a direct argument at the rational evaluation point $8/9$. Bugeaud and Yao use related approximations for Thue–Morse series evaluated at integer powers of a prime. [Bugeaud and Yao, Theorem 1.1](https://irma.math.unistra.fr/~bugeaud/travaux/p-adic18.pdf#page=3)

Let $t_j$ be the parity of the number of ones in the binary spelling of $j$. The signed series

$$
G(z)=\sum_{j\ge0}(-1)^{t_j}z^j=\prod_{i\ge0}(1-z^{2^i})
$$

has initial terms $1-z-z^2+z^3$. The rational function $R(u)=(1-2u)/(1-u)$ matches through degree two, and $G(u)-R(u)=2u^3+O(u^4)$ with integral power-series coefficients. Take $z=(8/9)^L$ for any positive block length $L$, and put $M=2^m$. Approximate $G(z)$ by

$$
A_m=\prod_{i=0}^{m-1}(1-z^{2^i})\,R(z^M).
$$

The difference has 2-adic valuation exactly $9LM+1$. The product preceding $R$ is a 2-adic unit, and the degree-three term of the error has strictly smaller valuation than every higher term. Before reduction the approximation has odd denominator $9^{L(M-1)}(9^{LM}-8^{LM})$. Both its numerator and denominator have ordinary absolute value at most $9^{2LM}$. If $G(z)$ were rational, clearing its fixed denominator and the denominator of $A_m$ would give a nonzero integer divisible by $8^{3LM}$ with absolute value at most a fixed constant times $9^{2LM}$. Since $8^3>9^2$, this fails for large $m$.

The unsigned digit series $F(z)=\sum_{j\ge0}t_jz^j$ obeys $2F(z)=1/(1-z)-G(z)$ and is therefore also irrational at $z=(8/9)^L$. For an equal-length block replacement, let $P_0(X),P_1(X)$ be the digit polynomials of the two blocks, read in time order from the constant term. Its series at $q=8/9$ is $P_0(q)/(1-q^L)+(P_1(q)-P_0(q))F(q^L)$. The coefficient of $F(q^L)$ is nonzero by the rational-root theorem, since the leading coefficient of the nonzero difference polynomial is $1$ or $-1$. A finite prefix likewise changes the value only by a rational offset and nonzero rational scaling. The argument is a paper proof and excludes these particular substitution schedules.

Claude pointed out that the same schedules already fail the [Lean repeat bound](../lean/CollatzPairFactorSeparation.lean). Thue–Morse has the equal blocks `1001` beginning at positions 4 and 8, indexed from zero. Applying its substitution $n$ times gives equal blocks of length $4\cdot 2^n$ beginning at $4\cdot 2^n$ and $8\cdot 2^n$. Any fixed prefix and any fixed equal-length block replacement preserve the limiting ratio $1/2$ between the repeated length and its later start. The bound for a fixed seed is $\log_8(9/8)\approx0.05664$. The separate irrationality proof illustrates a method to try on words with shorter repetitions.

The repeat bound also excludes all words read by an automaton with at most 17 states when it reads the binary index from most to least significant bit and ignores leading zeros (the output is unchanged if zeros are prefixed). Among the indices $0,\ldots,17$, two padded index strings reach the same state. If their indices are $a<b$, appending all possible $n$-bit suffixes gives equal blocks of length $2^n$ starting at $a2^n$ and $b2^n$. Since $b\le17$ and $8^{18}>9^{17}$, the repeats eventually violate $8^{j+k}<9^j(w_0+1)$ for every fixed seed. The deduction uses the existing Lean bound and does not formalize the automaton argument.

### An automatic word that passes the repeat test at every length

Write $b_n=1$ if $257$ divides $n$, and $b_n=0$ otherwise. Interleave the two binary sequences by taking $e_{2n}=t_n$ and $e_{2n+1}=b_n$. A binary-index automaton can compute this word. The last bit selects the track and the preceding bits encode $n$; the automaton can keep the parity of their digit sum and their residue modulo 257. The first sixteen labels, grouped in pairs, are `01 10 10 00 10 00 00 10`.

**The whole word passes the repeat inequality.** Let equal blocks of length $k$ start at $i<j$. For $k>540$ we have $257(k-1)\le4(j-i)$. Here is the argument.

- If the shift $j-i$ is odd, the comparison pairs a Thue–Morse interval with a marker interval. Every six consecutive markers contain a constant triple of zeros. Thue–Morse has no constant triple because $t_{2n}$ and $t_{2n+1}$ are complementary. Thus this case only allows short matches.
- If $j-i=2d$ and $k>540$, the marker tracks agree over at least 257 consecutive indices. One of those indices carries a 1, so $257\mid d$. Write $d=2^a u$ with $u$ odd. Since 257 is odd, $257\mid u$.
- At shift $d$ the two Thue–Morse tracks can agree on at most $4\cdot2^a$ consecutive indices. At an odd shift, any common interval must alternate, since each adjacent pair in one of the two occurrences starts at an even index. An alternating interval of length five would force three consecutive equal letters after halving indices, which the preceding observation excludes. A shift divisible by $2^a$ replaces every letter of the comparison at odd shift $u$ by a block of $2^a$ agreements or $2^a$ disagreements. At least $\lfloor k/2\rfloor$ letters participate on the Thue–Morse track. Thus $k-1\le 8\cdot2^a\le8d/257$.

In particular the upper limiting repeat ratio $k/j$ as $j$ grows is at most $4/257$, about $0.01557$. The integer-orbit bound permits ratios up to $\log_8(9/8)$, about $0.05664$. Even the finite inequalities are compatible with a single bound: take $B=8^{540}$. For $k\le540$ we have $8^{j+k}\le9^jB$. For $k>540$ the argument above gives $j\ge64(k-1)$ and $8^{65}<9^{64}$, hence $8^{j+k}\le 8\cdot9^j$. In both cases $8^{j+k}<(B+1)9^j$. This is a bound in the repeat test; $B$ has no claim to realize the word.

**The generating function excludes an integer seed.** With $F(X)=\sum t_nX^n$, summing the two tracks gives

$$
\sum_{j\ge0}e_jX^j=F(X^2)+\frac{X}{1-X^{514}}.
$$

At $X=8/9$ in $\mathbb Q_2$, the first summand is irrational by the rational approximation above with $L=2$. The second summand is rational. Their sum cannot equal $-9w_0$ for an integer $w_0$. The same reasoning works with every odd marker period $P\ge73$, with limiting repeat ratio at most $4/P$.

**What the comparison establishes.** Irrationality detects a word that satisfies every repeat inequality on its original labels. There is also a direct arithmetic explanation. If the word had an integer path, $u_n=w_{2n}$ would satisfy $64u_{n+1}=81u_n+9t_n+8b_n$. The difference $V_n=u_{n+257}-u_n$ cancels the marker term and satisfies $64V_{n+1}=81V_n+9(t_{n+257}-t_n)$. The $V_n$ are positive integers and strictly increase, since $17V_n>9$. Also $V_{n+1}<2V_n$. For $M=2^m>257$, the length-$4M$ Thue–Morse blocks at $4M$ and $8M$ agree. Their differences $t_{n+257}-t_n$ therefore agree for $4M-257$ steps. Iterating the difference recurrence shows that $64^{4M-257}$ divides $V_{8M}-V_{4M}$, a positive integer smaller than $2^{8M}V_0$. This is impossible as $m$ grows. The gain comes from separating a periodic component of the schedule. Automatic words without such a separation remain an open target.

Lean verifies the all-length repeat bound, its single numerical threshold, and the direct exclusion. The exclusion works for any positive period and any periodic sequence of nonnegative integers in the odd positions. The 2-adic generating-function evaluation is a paper proof. [Thue–Morse shifts](../lean/CollatzInterleavedRepeats.lean) · [Repeat inequalities](../lean/CollatzMarkerSchedule.lean) · [Exclusion by subtraction](../lean/CollatzMarkerProjection.lean)
