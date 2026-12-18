# Combining windows from the same Collatz orbit

On one aligned-pair Collatz path, let $w_i=(x_i+5)/2$ at the $i$th pair boundary, and let $e_i$ be 0 for the gap pair $(1,2)$ and 1 for $(2,1)$. The exact update is $8w_{i+1}=9w_i+e_i$. Write $\alpha=9/8$. The update implies $w_i+1\le (w_0+1)\alpha^i$. All states in the argument below belong to this one path. [Pair equations and growth bound](../lean/CollatzBalancedPairs.lean)

## A finite test from several windows

Pick $m$ starting positions $i_1,\ldots,i_m$. Write down the $k$ labels beginning at each position as a row. Suppose every column contains exactly $c$ ones. Then

$$8^k\mid c+\sum_{a=1}^m w_{i_a},\qquad
8^k\le c-m+(w_0+1)\sum_{a=1}^m\alpha^{i_a}.$$

Indeed, $S_t=\sum_a w_{i_a+t}$ satisfies $8S_{t+1}=9S_t+c$ for $0\le t<k$. Adding $c$ to the state gives $8(S_{t+1}+c)=9(S_t+c)$. Iterating gives $8^k(S_k+c)=9^k(S_0+c)$. Coprimality gives divisibility, positivity gives $8^k\le S_0+c$ for a nonempty list of starts, and the growth bound gives the result. This uses the same arithmetic as the existing transfer theorem for vanishing signed combinations of labels. Here the positive sum keeps the divisible initial quantity away from zero. [Lean proof and numerical bounds](../lean/CollatzPairColumnBalance.lean) · [Earlier transfer theorem](../lean/CollatzPairOrder.lean)

For example, consider these four columns at positions 4, 8, and 12.

| Start | First label | Second | Third | Fourth |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | 0 | 0 | 0 |
| 8 | 0 | 1 | 0 | 1 |
| 12 | 0 | 0 | 1 | 0 |

Every column has one 1. No two of the displayed rows are equal or complementary. Thus $4096$ divides $w_4+w_8+w_{12}+1$. The growth bound forces $w_0\ge\lceil(4096+2)/(\alpha^4+\alpha^8+\alpha^{12})-1\rceil=495$, whatever the four earlier labels were. The inequality applies to every physical seed realizing the displayed rows.

The recorded 60-pair minimum gives an example on an actual orbit. At positions 18, 26, and 38 its twelve-letter windows are `101001000111`, `011111111110`, and `110110111001`. Every column contains two ones, so $8^{12}$ divides $w_{18}+w_{26}+w_{38}+2$. An exact search of all distinct starts on the same 60 labels gives the following best growth-based lower bounds at each arity. At arity two it checks both equal and complementary windows. At arities three and four it checks every constant column sum. [Recorded orbit and labels](../claude/studio/seeds/minimal-seeds.csv)

| Starts examined | Winning positions | Length | Test | Required $w_0$ |
| ---: | --- | ---: | --- | ---: |
| 1,770 pairs | 27, 28 | 9 | Equal windows | 44,645,918 |
| 34,220 triples | 18, 26, 38 | 12 | Two ones per column | 584,494,450 |
| 487,635 quadruples | 24, 32, 33, 34 | 12 | Three ones per column | 419,435,217 |

The three-window bound is over thirteen times the best pair bound. A fourth distinct window gives a weaker best bound on this trace. The actual $w_0$ is much larger than any of the three. Run `python3 -B experiments/CollatzColumnBalance.py` to reproduce the search. The checker reconstructs the odd-to-odd orbit, searches all starts, and verifies divisibility and the exact state transfer at both ends of each winning window. [Checker](../experiments/CollatzColumnBalance.py)

Exactly $2^{28}5^4 3^4=13{,}589{,}544{,}960{,}000$ of the $2^{60}$ binary words obey the winning triple's twelve conditions. Among the twenty positions from 18 through 37, no compared pair $(18+t,26+t)$ may consist of two zeros. Grouping by residue modulo eight gives four three-vertex paths and four two-vertex paths. Each three-vertex path permits five binary fillings without adjacent zeros, and each two-vertex path permits three. These choices uniquely determine the twelve bits at positions 38 through 49 by the sum-two rule. The other 28 positions are free. Thus the same lower bound applies to all these words, independently of which ones occur from small seeds.

**A weighted comparison on the same orbit.** Repeating a start is equivalent to putting a positive integer weight on its row. At width 26 take the following weights in order at starts 0 through 34.

```
9,0,8,2,1,2,2,1,5,3,2,6,2,4,3,2,0,8,7,10,4,0,2,2,2,11,4,13,5,6,4,5,3,4,4
```

The 32 occupied starts have total weight 146 and every weighted column sums to 98. With $n_i$ denoting the displayed weights, $8^{26}$ divides $98+\sum_i n_iw_i$. Consequently every physical realization of these conditions satisfies

$$w_0\ge\left\lceil\frac{8^{26}+146-98}{\sum_i n_i(9/8)^i}\right\rceil-1=132{,}524{,}199{,}861{,}298{,}443{,}249.$$

Lattice reduction supplied integer vectors annihilating differences between columns. Integer optimization in that smaller space found the nonnegative weights. The default checker command above also replays the witness on the integer orbit using only Python's standard library. To check other weights on a recorded row, use for example `python3 -B experiments/CollatzColumnBalance.py --pairs 14 --weights 0,0,0,1,1 --width 8`. [Discovery script](../experiments/CollatzColumnBalanceSearch.py)

**On this particular word, 26 is the maximum possible balanced width** even with arbitrary nonnegative real weights. For width 27 consider the score $\sum_{t=1}^{26} y_t(e_{i+t}-e_i)$ with coefficients

```
189,-473,374,-247,167,-65,284,-502,271,-425,127,-298,441,-54,149,-291,-37,-83,12,-33,172,-181,498,-102,135,247
```

Its minimum over all 34 possible starts is exactly one, as the checker verifies directly. Any nonzero nonnegative weighting would therefore give a strictly positive total score. Equal weighted column sums would instead give zero. Every wider balance would restrict to a 27-column balance on its starts, so the exclusion holds at every greater width as well. This proves optimality of the width. Optimizing the seed bound is a separate question.

## How much of the word do the weights encode?

The 26-column conditions select **exactly two** of the $2^{60}$ binary words. One is the recorded word. The other drops its first label and appends a zero. To check completeness, assemble the $26\times60$ matrix $B$ whose rows are the shifted weights. Starting from the known binary solution $e$, every other integer solution has the form $e+z$ with $Bz=0$. Each entry of $2(e+z)-\mathbf 1$ is odd, so $e+z$ is binary exactly when the squared Euclidean norm of that vector is at most 60. The checker obtains a basis for the full integer kernel and enumerates lattice points in this sphere using exact rational bounds. These are counts of label words. Each individual word can occur for infinitely many initial integers. [Exact breadth check](../experiments/CollatzColumnBalanceBreadth.py)

Restricting the search to the first 30 labels gives a less specific certificate. Use starts $0,2,5,11,17,18$, with weight two at position 2 and one elsewhere. Its twelve column sums equal four. The seed inequality gives $w_0\ge2{,}779{,}396{,}785$. Fix the first eighteen bits. The last weight equals one, so each required column sum determines the next bit, or rejects the prefix if it would require a digit outside $\{0,1\}$. Exactly 35 of the $2^{18}$ prefixes pass all twelve tests. The independent final thirty bits give $35\cdot2^{30}$ accepted 60-letter words.

| Test derived from the record | Guaranteed minimum $w_0$ | Number of accepted 60-letter words |
| --- | ---: | ---: |
| Three windows | 584,494,450 | 13,589,544,960,000 |
| Six windows using only the first 30 labels | 2,779,396,785 | 37,580,963,840 |
| Weighted 26-column certificate | 132,524,199,861,298,443,249 | 2 |

The largest number describes a nearly complete specification of one record. The smaller bounds demonstrate how the same arithmetic can exclude small seeds across many distinct label words. None raises the previously computed minimum among **all** 60-pair trajectories.

## Schedules that separate three windows from two

Set $e_0=0$. At each scale $N=1,4,16,\ldots$, form three adjacent blocks of length $N$ beginning at $N,2N,3N$. For each $0\le t<N$, freely choose the triple $(e_{N+t},e_{2N+t},e_{3N+t})$ from $100,010,001$. Each positive index belongs to exactly one triple. At length $4N$ there are exactly $3^{(4N-1)/3}$ different prefixes. The construction allows independent choices at arbitrarily large scales.

**Every schedule so constructed is impossible on a fixed positive integer path.** At each scale the three-window test gives $8^N\le (w_0+1)(\alpha^N+\alpha^{2N}+\alpha^{3N})-2$. Since $\alpha^3<8$, the required lower bound on $w_0$ grows without bound.

**Uncountably many of these schedules pass every ordinary repeat and complement length test with one seed bound.** In fact they can have all such matches at positions $i<j$ of length at most $O(\log(j+2))$. Here a complement match means that the two compared labels sum to one at every position.

To see this, choose the three possible columns independently and uniformly. For specified $i<j$ and length $k$, the $k$ comparisons involve pairs of distinct indices. Drop the comparison touching index zero, if present. Each independent triple supplies three indices, and each index occurs in at most two comparisons. A comparison therefore shares one of its source triples with at most twelve comparisons, counting itself. A greedy choice gives at least $(k-1)/12$ comparisons using disjoint sources.

For two positions in the same triple, equality has probability $1/3$ and complementation has probability $2/3$. For positions in different triples the probabilities are $5/9$ and $4/9$. For either kind of match, independence on the selected comparisons thus bounds the probability by $(2/3)^{(k-1)/12}$. Choose $k_j=\lceil120\ln(j+2)\rceil$. The sum over $j\ge1$ of $2j(2/3)^{(k_j-1)/12}$ is finite. With probability one only finitely many $j$ admit even one match of length $k_j$. Each fixed pair has probability zero of matching forever by the same estimate. Enlarging the constant for the finitely many early matches gives the claimed logarithmic bound. Every singleton schedule has probability zero, so the set satisfying the bound is uncountable.

For comparison, an equal $k$-block requires $8^k\le w_j-w_i$, and a complementary $k$-block requires $8^k\le w_i+w_j+1$. The familiar necessary equal-block seed inequality is $8^k<(w_0+1)\alpha^j$. For the numerical comparison above we used the sharper estimate $w_j-w_i\le(\alpha^{j-i}-1)(w_i+1)\le(\alpha^j-\alpha^i)(w_0+1)$, applying the growth bound first at $i$ and then at zero. Even with this strengthening, one candidate integer $w_0$ passes every resulting seed inequality in these schedules. Indeed $8^k$ grows at most polynomially in $j$, whereas $\alpha^j-\alpha^i\ge(1-1/\alpha)\alpha^j$ grows exponentially. The finitely many initial inequalities can all be met by increasing $w_0$. The complementary upper bound likewise grows at least as fast as $\alpha^j$. Passing these necessary size tests means only that they yield a bounded lower bound for the seed. The three-window inequality gives an unbounded one on the very same schedules. [Earlier equal-block seed theorem](../lean/CollatzPairFactorSeparation.lean)

## What remains for Collatz

For a prescribed finite word, one can search the matrix of its observed windows for a nonnegative integer combination of rows with the same sum in every column. Repeated rows in the finite theorem above implement the integer weights. For a given seed bound $W$, a combination certifies exclusion as soon as its right-hand side evaluated at $w_0=W$ is below $8^k$.

**How many windows does a typical binary word require?** In an independent fair binary word, fix $d$ distinct starts whose largest is $J$. The probability that their next $k$ columns obey *any* affine relation with nonzero coefficient at the last start is at most $2^{d-k}$, even with unrestricted real coefficients. To prove this, condition on all bits before $J$. At time $t$ the relation must predict the newest bit $e_{J+t}$ as a linear functional of a $d$-component vector consisting of 1 and the other $d-1$ bits. This vector is known before seeing the newest bit. If it lies in the span of the earlier vectors, the preceding outputs already fix its value. Otherwise its rank contribution is one and there can be two possible outputs. Along any branch of the tree of admissible continuations at most $d$ steps can branch. Hence there are at most $2^d$ possible continuations among the $2^k$ equally likely ones. This argument allows overlapping windows.

For any fixed number $M$ of distinct starts this gives $k=O_M(\log(J+2))$ almost surely, by summing the bound over at most $(J+1)^M$ choices for those starts and taking $k$ a large multiple of $\log(J+2)$. Arbitrarily large positive integer weights on them are covered. In fact, almost surely one integer seed bound passes the size tests even when up to $J/200$ distinct starts are permitted. For large $J$, there are at most $(J+1)(200\mathrm e)^{J/200}$ such choices by $\binom Jr\le(\mathrm eJ/r)^r$. Take $k=\lceil J/18\rceil$. Multiplying the count by $2^{J/200-k}$ gives at most $(J+1)2^{-J/1800}$ since $400\mathrm e<2^{11}$. These probabilities are summable. Thus eventually every such relation has length less than $\lceil J/18\rceil$. Since $(9/8)^{18}>8$, $8^k$ then grows more slowly than $\alpha^J$. With positive integer weights and candidate seed $W\ge1$, the right-hand side of the size test is at least $W\alpha^J$, from the last start alone. Finitely many early $J$ can be handled by increasing $W$, since almost surely none of their finitely many support sets admits an infinitely long relation involving the last start. This limits what a universal argument based solely on words and a few windows could establish. It leaves open whether a surviving integer path forces extra structure.

**A finite alternative when the number of windows is unrestricted.** At any fixed width $k$ a constant column sum can always be found somewhere in any infinite binary word. For $k\ge2$, choose two equal $(k-1)$-blocks at starts $u<v$ and use the rows starting at every position from $u$ through $v-1$. Successive column totals differ by $e_{v+t}-e_{u+t}=0$ for $0\le t<k-1$. For $k=1$ any single row suffices.

On a *specified* finite segment, failure to find any nonzero nonnegative combination with constant column sums has an exact geometric interpretation. Project the observed length-$k$ window vectors onto the hyperplane perpendicular to $(1,\ldots,1)$. A balance exists if and only if zero belongs to their convex hull. Real convex weights can be chosen rational and scaled to integers because the vertices have rational coordinates. If zero lies outside, strict separation gives a vector $v$ with $\sum_r v_r=0$ and $\sum_{r=0}^{k-1}v_re_{i+r}>0$ at every observed start $i$. Write $b_r=-\sum_{s=0}^r v_s$ for $0\le r<k-1$. Then the linear score $\sum_{r=0}^{k-2}b_re_{i+r}$ strictly increases from $i$ to $i+1$, since its difference is exactly the displayed positive sum. Conversely, such a strictly increasing linear score excludes a balance on those starts. For a termination argument the unresolved part is quantitative: a balance must occur early enough and with sufficiently small integer weights to give an unbounded seed requirement.

**A quadratic delay at chosen widths, even with arbitrary weights.** Fix $p\ge3$ and $b=p-1$. Prescribe $e_{t+p}-e_t$ to be 1 at $t=0,b,2b,\ldots,(p-1)b$, and zero at other nonnegative $t$. This is possible with binary $e$: the pulses have distinct residues modulo $p$, so each residue class starts at zero and switches permanently to one after its own pulse. For every $0\le i\le(p-1)b$, the interval $[i,i+b)$ contains a pulse. Thus

$$\sum_{r=0}^{b-1}(e_{i+p+r}-e_{i+r})>0.$$

This linear functional on a window of width $k=p+b=2p-1$ has coefficient sum zero. It rules out *all* nonnegative balances on starts through $(p-1)^2$, regardless of the number of windows or the size of their weights. The seed test, by contrast, needs the last start $J<k\log(8)/\log(9/8)$ even for $W=1$. At these widths the delay exceeds that linear budget for all sufficiently large $p$.

A single infinite word can exhibit these delays at arbitrarily large widths. Given any already fixed prefix of length $a$, take $p>2a+3$ and use pulses at $p-2+sb$ for $0\le s\le p-2-a$. Their distinct residues $p-2-s$ are all at least $a$. Keep the first $a$ residue classes constant at their already specified bits. Start the unused classes at zero, allowing the selected ones to switch after their pulses. The first pulse is at $b-1$, and subsequent pulses are $b$ apart, so the same positive functional works from zero through the last pulse. Fix this construction only through the last required window, then extend again with a larger $p$. The result defeats a universal claim that a suitable balance must occur at *every* large width. Whether data from a particular integer force one at some other width remains open.

In this example the same obstruction supplies a different certificate after interchanging starts and offsets. The pulses are exactly $b$ positions apart, so the displayed positive sum equals **one** for every $0\le i\le J$, where $J$ is the last pulse. On a physical path put $D_i=\sum_{r<b}(w_{i+p+r}-w_{i+r})$. Each difference is positive because the states strictly increase. The label sum gives $8D_{i+1}=9D_i+1$, so $8^{J+1}\mid D_0+1$. The upper bound $D_0\le(w_0+1)(\alpha^p-1)\sum_{r<b}\alpha^r$ then gives a seed requirement exponential in $J$ up to a factor exponential only in $p+b$. Thus a long block that defeats *every* nonnegative balance at its chosen short width provides a strong **signed** balance at a different width. A separating linear functional on a general word may take many different positive values. Constancy here is what makes this second divisibility test possible.
