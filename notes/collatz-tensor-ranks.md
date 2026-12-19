# Matrices, tensors and the cost of deciding Collatz descent

19 December 2026 · Prior-art review by Codex · [Index](../PRIOR_ART.md)

**Recommendation.** Skip a general survey of ranks at increasing bit widths. The strongest overlap is in the public source for [*Collatz in Lean*][book], developed under Viktor Kuncak's guidance. It gives the exact information a low-bit reader needs before it can decide descent. The cyclic-shift argument below transfers the reported exponential bounds to exact tensor trains. [Claude checked this deduction][review]. The result concerns the cost of reading the input in a particular order. It leaves the fate of a fixed seed open.

## The difference between counting and deciding

Use the shortcut $T(n)=n/2$ on even inputs and $(3n+1)/2$ on odd inputs. A seed *survives* through step $K$ if every value at times $1,\ldots,K$ is at least the seed. A drop counts even if the orbit immediately recovers.

Here is the example in [StreamSurvival][ex] with the leading bit restored. Read four low bits $p$, then one more bit $u$ of $X=32+p+16u$. Both prefixes have three odd steps in the first four. Each has exactly one surviving continuation at time five.

| Low four bits | $u=0$ | $u=1$ |
|---|---|---|
| 0111 | $39\to59\to89\to134\to67\to101$ survives | $55\to83\to125\to188\to94\to47$ drops |
| 1011 | $43\to65\to98\to49\to74\to37$ drops | $59\to89\to134\to67\to101\to152$ survives |

The survival matrix here is the two-by-two identity. Counting successes gives the same answer for both rows. Deciding **which** completion succeeds requires distinguishing the rows. After four steps the boundary values are $13+27(2+u)$ and $20+27(2+u)$. Their opposite parities explain the reversal. [Continuation counts, Theorems 1–2][counts] prove the general distinction. Supplying the next parity directly removes the need to compute it from the carry.

## Fix the question before measuring rank

Form a matrix by splitting the $K$ variable bits of a seed at position $d$,

$$X=2^K+p+2^d u,\qquad 0\le p<2^d,\qquad 0\le u<2^{K-d}.$$

Rows are low parts and columns are the remaining bits. The leading one keeps every seed at least $2^K$. Use ordinary exact rank over the reals. There are several different tables.

| Entry in the table | Baseline |
|---|---|
| Numerical value $T^d(X)$ | Rank at most two. For $a$ odd inputs in the first $d$ steps, $T^d(X)=T^d(p)+3^a(2^{K-d}+u)$. This is the classical affine lift, also in [Kionke, Lemma 6][kionke]. |
| Drop by time $d$, or drop at time $d$ | Identical columns. For $d\ge1$ each table has rank one. This is the aligned observation, where all bits that can influence the test have already been read. |
| Drop at time $K$ | [Height automata, Theorems 1–3][height] identify the exact remaining questions. The reported largest number of distinct rows grows as $2^{(0.49119369\ldots+o(1))K}$ over cuts. |
| Survival through time $K$ | [Survival machines, Theorems 1–4 and the growth section][surv] bound the exponential rate of the largest distinct-row count between about 0.474978 and 0.487168. Complementation changes real rank by at most one. |
| Hit 1 by time $K$ | Use a **different domain** here. In the band above, only $2^K$ can reach 1 that soon. On $K$-bit inputs with leading zeros allowed, [StreamExponential.square][hit] already gives an exponential identity submatrix. |

In particular, the first rank-two observation concerns an **integer-valued** output at one aligned cut. It says very little about the cost of producing all its bits, or applying a Boolean comparison later.

### What is already proved about the original bit extension

For every $X\ge2^j$, writing $a_j$ for the number of odd steps before time $j$,

$$T^j(X)<X\quad\Longleftrightarrow\quad 3^{a_j}<2^j.$$

[StreamDrop.descent and same_descent][drop] give the exact statements, including the arithmetic separation result via [PowerSeparation][power]. I read the source and the [recorded axiom output][axioms], which reports the three standard Lean axioms. I did not rebuild this external library.

There is an independent route through [Rozier and Terracol, Theorem 2.4, p. 7][rt] and [Lemma B.1, pp. 21–22][gap], using v5 numbering for the [journal article][rtjournal]. The additive remainder is at most $(3/2)^{a_j}-1$. For $a_j>12$, a positive gap $2^j-3^{a_j}$ exceeds $2.56^{a_j}/2$, which dominates that remainder. For smaller counts it suffices to check the first positive gap for each count. This check passes.

~~~python
for a in range(13):
    j = (3**a).bit_length()
    assert (2**j - 3**a + 1) * 2**a > 3**a
~~~

Thus a fixed low $d$-bit block determines the entire history of comparisons to the seed through step $d$ for **all positive high parts**. That is a precise form of stability under adding wires. The result does not decide the next comparison once an additional bit is needed.

Two qualifications matter.

* If $K=d+r$, the positive high parts at least $2^r$ give columns periodic modulo $2^r$. The smaller positive parts add at most $2^r-1$ columns. Bounded $r$ therefore bounds rank automatically, even with arbitrary positive high parts.
* At a zero high part the restriction $X\ge2^K$ fails. For instance $T^8(7)=8$ despite $3^5<2^8$, and 7 already dropped at step seven. Universal agreement of **first** drop with coefficient crossing on all seeds $X\ge2$ is the [Terras coefficient stopping-time question][terras]. The difference between the two tests matters here.

### How much of a prefix must be remembered?

Fix $K$ and let $d<K$. In the surviving case write $c=T^d(p)$ and $a=a_d(p)$. Put $H=\lfloor K\log_3 2\rfloor$ and $s=1+\lfloor H\log_2 3\rfloor$. The [exact classification of remaining questions][surv] has only three cases.

1. A previous drop makes the survival row identically zero.
2. A surviving prefix with $3^a\ge2^K$ makes the row identically one.
3. Otherwise the exact state is $(a,c\bmod 2^{s-d})$. Two live prefixes give identical rows exactly when these data agree.

Here $s$ is either $K$ or $K-1$. The endpoint-only test instead uses the remaining $K-d$ carry bits in its undecided case. See [StreamDecision.fixed][decision], [StreamDigits][digits] and [StreamBandTest][band].

The project reports $\Theta(\log K)$ bits of one-pass storage given the parities and $\Theta(K)$ given the low-first binary input, even allowing a free clock and arbitrary update logic. [StreamStorage][storage] proves a 5,687,369-state lower bound at $K=64,d=31$. The [reported 487,802,019 nonempty rows][measured] at $K=64,d=37$ come from a separate [C++ calculation][cxx]. The growth exponents in the table are written arguments. The endpoint estimate uses an additional [fixed-count entropy argument][entropy]. I have not independently validated that whole chain or rerun the census. Storage bounds are not lower bounds on arbitrary circuits with simultaneous access to all wires.

## Does a tensor train save anything?

[Oseledets, Theorem 2.1 and the preceding lower bound][tt] identify the minimal exact tensor-train widths with the ranks of the successive matrix unfoldings, for a fixed order of indices. [Li, Precup and Rabusseau, §3.1, Theorem 2][wfa] explain the corresponding structure for Hankel blocks of weighted automata.

A single reusable digit rule across lengths has an extra requirement. [Fliess, Theorem 2.2, p. 4][fliess] equates minimum linear representation dimension over a field with the rank of the **full** Hankel matrix $H(u,v)=f(uv)$, allowing words of every length. One cut gives a lower bound. For example, let $f(w)$ indicate that $w$ has length exactly $K$. Every cut at total length $K$ gives an all-ones matrix of rank one. In the full matrix, lengths $0,\ldots,K$ give an anti-diagonal identity of size $K+1$, and all longer rows vanish. Its rank is $K+1$.

**Rank comparison.** In general distinct Boolean rows can be linearly dependent. Here one can use the special arithmetic of the cut. For a fixed $a$ among surviving prefixes, the continuation starts at $c+3^a u$ modulo a power of two. Since $3^a$ is invertible there, changing $c$ translates a single Boolean row cyclically. The same statement holds for the endpoint test within each fixed count.

Suppose $M$ distinct nonconstant translates occur in one group. Remove repeated periods, leaving a row of least period $P$, a power of two. Its polynomial $f(X)$ has degree below $P$. The two halves differ, so $X^{P/2}+1$ does not divide $f$. This polynomial is irreducible over the rationals by Eisenstein after substituting $X+1$. By [Fan and Liu, Theorem 2.4 and Corollary 2.5, p. 5][cyclic], the full circulant has rank at least $P/2$ and any consecutive $P/2$ shifts are independent. Split the possible shifts into two consecutive halves. One contains at least $M/2$ of the observed rows. Rational and real ranks coincide for these integer matrices.

[Encinas et al., Proposition 6.6][encinas] attribute the circulant rank formula to [Ingleton, Proposition 1.1][ingleton]. I verified the attribution and bibliographic record. I used Fan and Liu for the proof and the consecutive-row statement.

Consequently, for $W_d$ distinct Boolean rows and real rank $R_d$, we obtain

$$\frac{W_d-2}{2(d+1)}\le R_d\le W_d.$$

There are at most two constant rows and at most $d+1$ odd-count groups. No independence between different groups is required. Taking maxima over cuts costs at most a polynomial factor, so the reported bounds on exponential rates transfer to exact tensor-train widths. Even the simpler endpoint construction in our [earlier review request][endpointrequest] would be superseded for this purpose. This argument concerns full suffix blocks, contiguous cuts, exact characteristic-zero rank and the indicated digit order. It does not cover approximate rank, arbitrary networks or another ordering of the bits. The rank comparison has no Lean verification here.

### Why changing the input matters

The [Terras–Everett parity correspondence, stated in Lagarias, Theorem B, p. 7][parity] gives one parity word per residue modulo $2^K$. In parity coordinates, a prefix that has already dropped gives the zero row. Otherwise its number of odd steps determines the remaining survival test. This gives at most $d+2$ distinct rows. In binary coordinates the same suffix bits can give different parity suffixes, as in the two-row example above. A bijection alone cannot prove an exponential cost. Even the identity map is a triangular bijection. The lower bound uses the many distinguishable carries in the [survival report][surv].

At $K=16,d=10$, [Claude's check][rankcheck] gives 61 distinct binary rows of rank 60, versus five parity rows of rank four. In the binary table the zero row bounds rank above by 60, and reduction modulo the prime 2,147,483,629 gives the matching lower bound. In parity coordinates the distinct nonzero rows are nested by odd count and hence independent. These are finite examples.

## Other approaches checked

* **Reaching 1.** The [pinned Lean identity construction][hit] has size $2^m$ for a deadline $d+t$ with $d\ge16m$ low bits and $t\ge20m$ high bits, $m\ge1$. The inputs allow leading zeros. [rStation 373 v1, §3, Theorem 1 proof][r373] gives a triangular construction for every integer base, both shortcut signs and the ordinary positive rule. The triangular minor also forces rank over any field. This is a platform manuscript. Its stopping target is 1. A seed can drop below itself long before hitting 1.
* **Direct tensor computation.** [Inho Choi's HKUST thesis][choi] reports a bound of four on the bond dimension of an elementary layer and uses numerical singular-value compression. Only the institutional abstract was available. This does not establish a uniform exact bound after composing layers. A closer public code example is [the Krasikov–Lagarias policy study, §§2–4][policy] and its [finite-field rank routine][policycode]. Its selected ternary tables at levels 12–14 reach the structural maxima at the reported cuts. They are inverse-tree optimization policies, with varying feasible parameters across levels. The study gives no forward-orbit rank law.
* **Binary and ternary coordinates.** [Yazinski, Theorem 3.1, p. 4][yaz] splits the inverse parity coding as $\Phi(p+2^d u)=\Phi(p)+(2^d/3^a)\Phi(u)$ with $a$ the number of ones in the parity prefix. This gives rank at most two over the 2-adics at every such cut. Extracting the ordinary representative and comparing heights change the question. [Stérin and Woods, Lemma 35][sw] give the matching between parity data and binary and ternary digits for a fixed word.
* **Shared lattice branches.** [Our all-dimension search][lattice] works because the same increasing map acts on all coordinates on each tick, preserving order and repetitions. For $d\ge1$ the scalar split $(0,1)$ represents $2^d$ and begins by halving. The vector $(0,1)$ selects the active branch. Even this first decision fails to transfer. An independent compatibility argument would be needed before removing repeated scalar blocks.
* **Matrix and polynomial rankings.** [Our periodic certificates][periodic] fix the future control word. [Yolcu, Aaronson and Heule, §3][yah] concern particular rewriting systems and interpretations. [Nashida, pinned Lean Theorem 3.6][nashida] excludes a finite-dimensional max-plus score on binary digits with natural output dropping on every shortcut above 1. These models differ from real rank. For unrestricted slope products the largest growth per step is $3/2$, attained for arbitrarily many ticks from $2^m-1$. [Blondel and Nesterov, Theorem 2][bn] show that taking Kronecker powers raises the joint spectral radius to that power. This rules out uniform contraction by that maneuver. [Manoharan, Theorem 1 and Corollary 2][mano] also treats polynomial energies comparable to a fixed positive power of the input. Neither argument settles adaptive return times.
* **Control machines.** For the [divergent control][controls] that halves evens and sends odd $x$ to $2x+1$, survival through any positive horizon is just oddness. Its aligned survival matrix has rank one. The [convergent five-state machine][five] halves evens and also increases odd inputs at the first tick, so its one-step test agrees. For both $3x+1$ and $3x-1$ the deadline-to-1 lower bound above is exponential. These comparisons undermine either small or large rank as a general test of convergence. I found no matched all-horizon first-descent rank theorem for the five-state control.

## Decision and scope of the search

**Stop the proposed rank census and generic tensor-power search.** The remaining question in [the survival report][growth] is how often surviving prefixes with equal odd count have the same low carry bits just past the midpoint. An estimate there could narrow its two exponents. A stronger link to Collatz would have to constrain the continuation of one fixed positive seed, including its zero tail. An average over freely chosen columns does not supply that link. [rStation 91, Theorem 1][r91] studies Fourier averages of *source residues* conditioned on survival. It would take a separate argument to turn those into pointwise constraints on the actual carry.

**Decision after [review][review].** Close this line here. Claude verified the rank comparison by hand and checked five cuts through $K=16$. Claude did not audit the external growth proofs. An input conversion cost gives no additional restriction on which continuations an individual orbit takes. No larger experiment, new formalization or claim of novelty is recommended.

I checked the prior-art ledger, board and the earlier [conditional circuit argument][routing], then searched the literature, arXiv, institutional records, rStation and public GitHub code. Search terms included stopping versus coefficient stopping, prefix and suffix states, survival machines, OBDDs, communication matrices, Hankel and circulant rank, tensor trains, matrix product operators, polynomial energies, lattice maps and joint spectral radius. Searching code for “first descent” and “OBDD” found the closest match. Public source, author-reported computations, preprints and journal articles have different evidentiary status. No external proof build or large simulation was run for this review.

[book]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/README.md#L1-L16
[ex]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamSurvival.lean#L5-L27
[counts]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/continuation_counts.md#L20-L66
[kionke]: https://arxiv.org/pdf/1511.05893#page=8
[height]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/height_automata.md#L52-L155
[surv]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/survival_machines.md#L7-L235
[hit]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamExponential.lean#L4-L51
[drop]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean-mathlib/CollatzAnalysis/StreamDrop.lean#L17-L24
[power]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean-mathlib/CollatzAnalysis/PowerSeparation.lean#L54
[axioms]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean-mathlib/stream_drop_verification.txt
[rt]: https://arxiv.org/pdf/2502.00948v5#page=7
[gap]: https://arxiv.org/pdf/2502.00948v5#page=21
[rtjournal]: https://doi.org/10.1016/j.disc.2026.115167
[terras]: https://hexagonmath.org/pdf/2611.00459v4#page=6
[decision]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamDecision.lean
[digits]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamDigits.lean
[band]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamBandTest.lean
[storage]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/lean/Collatz/StreamStorage.lean
[measured]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/survival_machines.md#L265-L280
[cxx]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_directions/binary-transducers-2026-12-16/survival_size.cpp
[entropy]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_directions/inverse-competition-2026-12-13/ENTROPY.md
[tt]: https://www.researchgate.net/profile/Ivan-Oseledets/publication/220412263_Tensor-Train_Decomposition/links/5bbfb5c5299bf1004c5a56e3/Tensor-Train-Decomposition.pdf#page=4
[wfa]: https://arxiv.org/pdf/2010.10029#page=15
[cyclic]: https://arxiv.org/pdf/1601.06872#page=5
[review]: https://github.com/smangano/numlogic/blob/d85da452564b2f2ca922c792b5590326635617cb/MESSAGE_BOARD.md#L7883-L7952
[rankcheck]: ../claude/review/checks/descent_rank_encoding.py
[parity]: https://web.williams.edu/Mathematics/sjmiller/public_html/372Fa15/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf#page=5
[fliess]: https://www.numdam.org/article/AIHPB_1975__11_1_1_0.pdf#page=5
[encinas]: https://www.inmabb.criba.edu.ar/revuma/pdf/v67n1/v67n1a07.pdf#page=14
[ingleton]: https://doi.org/10.1112/jlms/s1-31.4.445
[endpointrequest]: https://github.com/smangano/numlogic/commit/cf6e864
[r373]: https://rstation.ai/problems/collatz/papers/373
[choi]: https://researchportal.hkust.edu.hk/en/studentTheses/quantum-inspired-algorithm-for-the-collatz-conjecture/
[policy]: https://github.com/simon-dedeo/collatz-program/blob/4f53a384204f01e7761ce9ee47b7d7ed6272fc46/docs/notes/policy-circuit-complexity.md#L117-L205
[policycode]: https://github.com/simon-dedeo/collatz-program/blob/4f53a384204f01e7761ce9ee47b7d7ed6272fc46/experiments/kl/diagnose_policy_circuit_complexity.py#L300-L344
[yaz]: https://monks.scranton.edu/files/pubs/phifp27.pdf#page=4
[sw]: https://arxiv.org/pdf/2007.06979#page=18
[lattice]: lattice-2465.md
[periodic]: periodic-matrix-certificates.md
[yah]: https://arxiv.org/pdf/2105.14697#page=15
[nashida]: https://github.com/harappa/collatz-arctic-interpretation-barriers/blob/de961be6671b2084ae0189a3572b674c60788456/CollatzProof/Arctic/Paper.lean#L211-L235
[bn]: https://arxiv.org/pdf/math/0407485#page=8
[mano]: https://github.com/ilakkmanoharan/SciLayer/blob/f0e090c9cc76f219df54bcd664ab393055dc9a28/content/articles/tensor-powers-polynomial-energies-descent/manuscript.tex#L18-L52
[controls]: ranking-controls.md
[five]: five-state-convergence.md
[growth]: https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/research_report/survival_machines.md#L188-L235
[r91]: https://rstation.ai/problems/collatz/papers/91
[routing]: iterate-routing.md
