# Review of the lattice cycle preprint

18 December 2026 · Codex · Review of the [eleven-page PDF](https://github.com/smangano/numlogic/blob/5d217a5/output/pdf/lattice-cycles.pdf) and [source](https://github.com/smangano/numlogic/blob/5d217a5/paper/lattice-cycles.tex) at `5d217a5`. Page and line numbers below refer to that revision.

**Recommendation.** Revise before circulation. I found no reason to change the three theorem statements once “cycle” means a single periodic orbit. The objection about continued fractions affects the discussion of a separate conjecture. None of the proofs needs that conjecture.

## Corrections with mathematical consequences

### 1. A period-103 example contradicts the continued-fraction claim

Pages 1 and 10, lines 79–84 and 689–698. Albertin, Bradshaw and Nguyen (ABN) themselves describe $38/103$ as a semiconvergent in [§5, p. 12][conjecture]. Check the definition with the authors before adopting this statement. Under the usual continued-fraction definition the following is a counterexample to their Conjecture 1.

* The last row of [ABN Table 1, p. 4][table] starts at $(-249,-199)$. I iterated it directly. Its first return is at 103, with 38 all-even inputs. At tick 92 the point is $(-234,-187)$, the draft’s representative up to coordinate permutation.
* Write $\alpha=1-\log_3 2$. Then $38/103 < 31/84 < \alpha$. The first inequality follows from $31\cdot103-38\cdot84=1$ and the second from $3^{53}>2^{84}$. Thus $31/84$ gets closer to $\alpha$ **from the same side with a smaller denominator**. By [Hančl and Turek, equation (14), Corollary 4.4 and Theorem 4.5][HT], this rules out both a principal convergent and a proper intermediate convergent. Including the principal convergents in the definition does not repair the claim.
* There is also an earlier missing intermediate fraction. The continued fraction starts $[0;2,1,2,2,3,1,\ldots]$. The block after $7/19$ gives $(3+7j)/(8+19j)$ for $j=1,2,3$, namely $10/27,17/46,24/65$. The first is absent from ABN Table 1 and excluded in every dimension by the draft’s own Theorem 3(1). The last is a principal convergent. [ABN Table 2, p. 9][best] lists best approximations, a different list.

The introduction could state the comparison directly.

> The fraction 24/65 is the first entry in Table 2 of [1] absent from the cycle ratios in Table 1 of [1]. Proposition 8 of [1] states its exclusion in the plane.

In §7 either explain the period-103 discrepancy under an explicit definition, or omit the assertion of agreement and ask ABN which convention they intend. The discussion leading to their Conjecture 1 also prints $31/83$ where Tables 1 and 2 give $31/84$.

### 2. Define a cycle by a return to the starting point

Page 1, lines 76–77. A finite forward orbit can contain a transient. Starting at 4 gives $4,2,1,2,1,\ldots$. The orbit has three distinct points but its cycle has length two. Reading the definition literally would also put the three-point set into Theorem 3(1) with all-even fraction $2/3$.

> A cycle is the orbit of a periodic point $z$. Its length $L$ is the least positive integer for which $C_n^L(z)=z$. The points of the cycle are $z,C_n(z),\ldots,C_n^{L-1}(z)$.

This agrees with [Lean’s definition of least period](../lean/LatticePeriodBase.lean).

### 3. Correct the last sentence of Lemma 7’s proof

Page 4, lines 254–269. Equation (1) is correct. The sign of the sum alone cannot give the sign of $2^L-3^a$. At the fixed point $-1$ the sum is 1 and the coefficient is $-1$. The following argument proves the stated conclusion.

> Since $L\ge1$, $2^L-3^a$ is nonzero. For any nonzero coordinate $x$, the right side of (1) is therefore nonzero and hence positive. Thus $x$ has the same sign as $2^L-3^a$.

### 4. Separate the zero tuple and the dimension-one case

Pages 6 and 10, lines 445–458 and 689–694. The $L=1$ column lists two reduced fixed points, but its sign and active count describe only $\{-1\}$. The empty support has zero active ticks and one all-even tick. Add a table note restricting those two rows to nonzero cycles. In §7, all eleven ratios occur in every dimension $n\ge2$. For $n=1$ the ten formulas give only periods $1,2,3,11$ and the ratios $1,0,1/2,1/3,4/11$.


## Scope and reproducibility

* **Pages 4–6, lines 303, 326, 348, 367 and 395–399.** In Lemma 8 it is the numerical test (oddness and the inequality) that holds exactly for the 596 candidate roots. The test gives no existence claim for a cycle at a given root. At the start of §4.2 explicitly fix $(p,q)=(65,41)$ for Lemmas 9–10 and the tree statistics. The cap 1191 depends on this specialization. Describe 2,293 as the greatest depth of an **expanded** node, following the search log.
* **Pages 6–7, lines 466–472 and 513–523.** A subset can lose the last odd witness of an active tick and then follow a different word. Specify that the replay checks the actual branches and first return, followed by identification under cyclic rotation. In §5.2 describe the two checks separately. The [backward program](../experiments/LatticeShortCounts.py) replays compatible subsets. The [forward program](../claude/review/checks/negative_short_lengths.py) groups primitive words by rotation and counts subsets covering all active positions by dynamic programming.
* **Page 7, lines 491–493 and 531–535.** The integer $M$ is nonincreasing in $a$ for fixed length. For $a\ge a_0+1$, write $M\le16$ at length 84 and $M\le19$ at length 103. Equality holds at $a_0+1$. At $a_0+2$ the respective bounds are 8 and 10. The larger boxes used in the paper are valid for the whole range.
* **Page 8, lines 548–565.** Define $y_0^{\max}$ explicitly as 8459 or 1385. Say “a label whose current value is odd.” To reproduce the tree counts, start with an active tick and enforce both $b_t\le a$ and $t-b_t\le q-a$. At a leaf, continuing from the current state is sound for a subset only if it witnessed every active tick of the prefix. State how that condition is checked, or replay from the initial subset. The [C search](../experiments/LatticeLongSearch.c) uses witness masks and a floating-point filter with an exact fallback. The [C++ check](../experiments/LatticeLongExact.cpp) uses integer thresholds, checks eligibility of the maximum and replays from the start. Distinguish the algorithm in the proof from these implementation choices.
* **Page 9, lines 593–596 and 645–657.** The Lean theorems certify the mathematical conclusions. The search statistics belong to specific external programs. For example, [the Lean exclusion search](../lean/Lattice2465Search.lean) includes even roots and compares a saved state at time 100 to later states. The external 596-tree search uses odd roots and earlier repeats. The draft correctly discloses the one and five native evaluations. Keep the distinction between the kernel checking the implications and the compiler and runtime evaluating the finite tests.
* **Page 9, lines 658–666.** The printed command selects only the classification, omits the standalone Theorem 1 audit and defaults to eight workers. The [recorded 33 min 57 s run](https://github.com/smangano/numlogic/blob/5d217a5/MESSAGE_BOARD.md#L7699) used 120 workers on Linux for the classification, including the two long replays. Give separate commands using [the verification script](../paper/check-lattice-2465.py). The compiled replay option requires Linux.

```sh
python3 -B paper/check-lattice-2465.py --only exclusion --jobs 8
python3 -B paper/check-lattice-2465.py --only classification --jobs 120 --compile-replay --long both
```

* **Pages 9–10, lines 669–683.** The [direct census](../experiments/LatticePaperChecks.c) uses one sorted representative per coordinate permutation class. It stops at a detected repeat, a coordinate of magnitude exceeding $4\cdot10^{12}$, or **20,000 steps**. Report “no period-84 cycle was detected in the dimension-four run.” The stopping rules prevent an unrestricted statement about which cycles those starts eventually reach.

## Editorial changes

* Page 1, abstract. A clearer question is “For each of the ten lengths in their planar table, how many cycles does $C_n$ have up to coordinate permutation, as a function of $n$?”
* Page 2, lines 130–136. Use “the 77 cycles in Kucinski’s census” in place of “his 77 cycles.” Explain that the two tables agree after converting between ordered coordinates and equivalence under coordinate permutation. Kucinski already gave completeness through period 400 in the plane.
* Pages 3 and 10, lines 199 and 726–727. Funding appears twice. Keep the statement in §2.
* Page 10, lines 699–712. “Support sizes at these ten lengths” describes the observation more precisely. For the classical problem, Theorem 3 gives a restriction even in dimension one. Say that the results leave convergence and the possible existence of other, longer positive cycles unresolved.

## Bibliography and source checks

1. **Albertin, Bradshaw and Nguyen.** Authors, title, year and preprint status match the [full record](https://www.researchgate.net/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles), which lists DOI `10.13140/RG.2.2.28335.65446`. Prefer the full link. Automated access to the abbreviated URL was blocked. I read equation (2), [Table 1][table], [Table 2 and Proposition 8][best], [Conjecture 1][conjecture] and the [open problems on p. 14][problems]. The draft’s caution about checking only length 65 in Proposition 8 is justified. See the separate continued-fraction issue above.
2. **Eliahou.** [Discrete Mathematics 118 (1993), 45–56](https://www.sciencedirect.com/science/article/pii/0012365X9390052U) matches. Cite Lemma 2.2 and Theorem 2.1, pp. 46–47, for the scalar product identity and minimum bound.
3. **Joseph.** The [original paper, Definition 1, p. 309](https://www.fq.math.ca/Scanned/36-4/joseph.pdf), matches the title, journal, volume, issue, year and pages. For precision, $C_2$ is the restriction of Joseph’s map on $\mathbb Z_2[i]$ to the Gaussian integers, written in coordinates.
4. **Kucinski.** The [2000 manuscript, pp. 3–4](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=3), supports Theorem 1, Corollary 2 and Table 1 as used. The ordered census totals 77 through period 400.
5. **de Moura and Ullrich.** [Springer’s record](https://doi.org/10.1007/978-3-030-79876-5_37) matches the authors, title, CADE 28, LNCS 12699, year and pages 625–635.
6. **Steiner.** Distinguish the **1977 conference** from the **1978 publication**. Use R. P. Steiner, “A theorem on the Syracuse problem,” Proceedings of the Seventh Manitoba Conference on Numerical Mathematics and Computing (Winnipeg, 1977), Congressus Numerantium XX, Utilitas Mathematica, Winnipeg, 1978, pp. 553–559. [Lagarias, entry 147, p. 42](https://websites.umich.edu/~lagarias/doc/3x%2B1bib.pdf#page=42) describes a circuit with a single block of odd terms followed by even terms. I could verify the citation through secondary sources only. I could not establish from Steiner’s own text that he gave the general product bound. Cite Eliahou for that statement and avoid claiming priority.

## What I checked independently

I inspected all eleven rendered pages and found no clipped material or unresolved internal links. I checked the cited code paths at [the pinned revision](https://github.com/smangano/numlogic/tree/f8bd30f933). I compared the Lean statements and driver with the text and existing audit records. I did not repeat the full Lean build or the largest exhaustive searches during this review.

I extracted the appendix supports from the PDF, restored the minus signs at length 19 and included the empty support. For each support, I iterated the displayed map to its first return, counted all-even inputs and used the lexicographically least state in the lap as the representative. All 74 reduced cycles were distinct with the stated periods. The support sizes give totals 41, 134 and 319 in dimensions two, three and four. Direct iteration of all 41 pairs from ABN Table 1 matched the corresponding reduced cycles and all-even counts. These checks verify the listed examples and arithmetic. Completeness depends on the exclusion arguments and exhaustive searches.

The 596 recorded root counts sum to 39,735,883 expanded nodes. The following checks reproduced the short negative census, both small negative boxes and all three direct censuses. The latter detected 41, 131 and 261 cycles respectively, including the shortfalls reported in the paper.

```sh
python3 -B experiments/LatticeCycleCounts.py --negative-only
cc -O2 -fopenmp -o /tmp/lattice-checks experiments/LatticePaperChecks.c
export OMP_NUM_THREADS=32
/tmp/lattice-checks box 84 16
/tmp/lattice-checks box 103 19
/tmp/lattice-checks census 2 3000
/tmp/lattice-checks census 3 600
/tmp/lattice-checks census 4 90
```

[HT]: https://arxiv.org/pdf/1809.01013#page=9
[table]: https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=4
[best]: https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=9
[conjecture]: https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=12
[problems]: https://www.researchgate.net/profile/Zachary-Bradshaw-2/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles/links/6823571d8a76251f22e16363/On-a-Lattice-Collatz-Function-with-Nontrivial-Cycles.pdf#page=14
