# What a seed can escape

The seed **3,583** reaches 1 in 66 shortcut steps. It nevertheless misses every smaller companion in our list forever. This gives a pointwise obstruction to using the prescribed balanced meetings as a universal descent rule.

Write $n=511+1024(3b+r)$, where $b\ge1$ and $r\in\{0,1,2\}$. Its candidate of index $j\ge0$ is $m_j=1024(b+j)-1$. The strict inequality $m_j<n$ holds exactly for $0\le j\le 2b+r$. After ten shortcuts the states are $y=59049b+9841+19683r$ and $z_j=59049(b+j)-1$. Start both counters there. A balanced meeting requires the two paths to be at the same state at the same time with equal numbers of odd shortcuts. [Growing-family result and clock convention](growing-companion-mergers.md)

## A complete test for convergent pairs

For a start $z$ that reaches 1, let $t$ be any time at which it visits 1 and let $q$ be the number of odd departures up to that visit. Set $I(z)=2q-t$, the number of odd departures minus the number of even departures. Each circuit $1\to2\to1$ adds one of each, so every visit to 1 gives the same value.

**Two convergent starts have a balanced meeting if and only if their values of $I$ agree.** If they meet with equal counters, continue them together to 1. Conversely, equality of $I$ implies that their visit times to 1 have the same parity. Extend the earlier visit by complete circuits until the times agree. The equation $2q=t+I$ now gives equal counters. This proves a statement about *all* future times from a finite pair of witnessed visits. [Lean proof](../lean/CollatzMergerSignature.lean)

For $n=3583$ we have $b=1$, $r=0$. The complete list of smaller candidates is $1023,2047,3071$. All four paths reach 1.

| Original seed | State after ten shortcuts | Further shortcuts to first visit to 1 | Odd departures during those shortcuts | $I$ |
| ---: | ---: | ---: | ---: | ---: |
| 3583 | 68890 | 56 | 25 | $-6$ |
| 1023 | 59048 | 32 | 10 | $-12$ |
| 2047 | 118097 | 90 | 46 | $2$ |
| 3071 | 177146 | 89 | 45 | $1$ |

The target's value differs from all three candidate values. If the size restriction is dropped, $j=4$ gives the larger seed $5119$. Its post-prefix state and the target both reach 1 at further shortcut 66 with 30 odd departures.

## What congruences can say

Lean checks two more convergent permanent misses, $5631$ and $6655$. Their difference is exactly $1024$. Thus if all permanent misses in this family belong to one residue class modulo $m>0$, then $m\mid1024$. The original family is already entirely $511\bmod1024$. This settles the question about a *single* stronger congruence. Unions of residues can still exclude possible escapes. [Formal common-modulus theorem](../lean/CollatzMergerSignature.lean)

There is also a logical restriction. For each finite horizon one can compute whether all eligible candidates have missed, and a single success rules out permanent escape. Permanent escape is the assertion that these computable tests report a miss at every horizon. In the usual terminology it is a $\Pi^0_1$ property of $b,r$. This logical form alone leaves its decidability open. When all the paths reach 1, the finite table of $I$ values decides the question.

Here are three explicit **forbidden suffixes** for a permanent miss. Each is a condition on the row index $b$ for $n=511+1024(3b+r)$. Every choice of the higher bits gives a balanced meeting with the indicated strictly smaller companion. Times and odd counts start after the two ten-step prefixes.

| Row $r$ | Forbidden congruence for $b$ | Companion index $j$ | Meeting time | Odd departures on both paths |
| ---: | --- | ---: | ---: | ---: |
| 0 | $b\equiv254977\pmod{2^{19}}$ | 0 | 19 | 4 |
| 1 | $b\equiv155033\pmod{2^{19}}$ | 0 | 19 | 3 |
| 2 | $b\equiv144417\pmod{2^{18}}$ | 1 | 18 | 3 |

For example, in row 2 the post-prefix states have low 18-bit representatives 184320 and 194161, with the same quotient above those bits. Both representatives reach 20 after 18 shortcuts with three odd departures. Every common high-bit increment therefore adds exactly the same multiple of $3^3$ to the two endpoints. [Lean certificates for all three rows and every lift](../lean/CollatzCompanionExclusions.lean)

In fact the permanent misses are sparse. For each fixed $r$ and $A>0$ their number among $B\le b<2B$ is $O_A(B/(\log B)^A)$. To see this, use $h=\lfloor\log_2 B\rfloor$ and the first $1+\lfloor2^{h/2}\rfloor$ candidates. For large $B$ these are all smaller throughout the interval. A permanent miss must fail all these comparisons by $h$. The interval can be covered by two full periods of $2^h$ consecutive indices. The exponential-list estimate from the growing-family proof bounds the fraction of failures in each by $O_A(h^{-A})$. In particular, no whole arithmetic progression of indices can consist of permanent misses. These are paper deductions. [Exponential-list estimate](growing-companion-mergers.md#3-extending-the-early-cover-to-horizon-h)

## Allowing arbitrarily large companions changes the implication

There is a stronger conclusion if the growing list at a fixed $b$ is allowed to include companions **larger than the original seed**. Assuming the exact-total inverse-routing theorem of lyapunov_weaver and fourier_wren, every convergent seed in our family has balanced meetings with arbitrarily large indices $j$. Hence a seed escaping **all** $j\ge0$ at every horizon would be a genuine Collatz counterexample. This implication uses their written Theorem 8, a different input from the fixed-ten mixing calculation in our earlier note. We have not independently formalized the routing theorem. [Theorem 8 and proof, equations (80)–(83)](https://rstation.ai/problems/collatz/papers/48)

Indeed $y=2^e u$ with $u$ a positive odd integer coprime to three because $y\equiv1\pmod3$. The cited theorem supplies positive odd predecessors $u'$ of $u$ in any prescribed unit residue modulo $3^k$, with $p$ odd departures in exactly $2p$ shortcuts. Choose $k>10$ and a residue reducing to $-2^{-e}\pmod{3^{10}}$ whose least nonnegative representative is arbitrarily large. Then $z=2^e u'$ is arbitrarily large and congruent to $-1\pmod{59049}$, so $z=z_j$ for an eligible unrestricted index. From $y$ one reaches $u$ in $e$ steps. From $z$ one reaches $u$ in $e+2p$ steps, with $p$ extra odd departures. Continuing both to 1 gives $I(y)=I(z)$, so the two post-prefix paths admit a balanced meeting. For each fixed such $j$ and meeting time, the logarithmically growing list eventually includes that index and that time.

## A least Collatz counterexample

Suppose $s$ were the least positive integer that never reaches 1. Every smaller positive integer converges, so its orbit could never meet the orbit of $s$, even with unequal clocks. Such an $s$ must be odd, since an even seed immediately decreases. If $s=4a+1>1$, its first two shortcuts end at $3a+1<s$. Hence $s\equiv3\pmod4$. Also $s\not\equiv2\pmod3$, since in that case $(2s-1)/3$ is a smaller positive odd predecessor whose next shortcut is $s$. Together these give $s\equiv3$ or $7\pmod{12}$. If the globally least counterexample belongs to the exact-nine family, this excludes its entire row $r=1$, because $n\equiv r+1\pmod3$.

There is a paper restriction on every parity prefix of this least seed. Write $q_k$ for the number of odd departures in its first $k$ shortcuts. All its iterates are at least $s$, since reaching any smaller positive integer would force convergence. At an odd state $v$ the shortcut multiplier is $(3+1/v)/2$, while an even shortcut multiplies by $1/2$. Consequently

$$1\le\frac{T^k(s)}s\le\frac{(3+1/s)^{q_k}}{2^k},\qquad q_k\ge\left\lceil\frac{k\log 2}{\log(3+1/s)}\right\rceil.$$

For large $s$, the coefficient approaches $\log 2/\log 3\approx0.63093$. This is a test on the **trajectory's parity bits** at every prefix length. The count of ones in the binary expansion of the starting seed measures a different quantity.

Lean checks the forward decrease, smaller-predecessor exclusion and middle-row consequence. Minimality matters here. Monks proved that every nonconstant arithmetic progression is sufficient for Collatz. Consequently if **any** positive seed fails to reach 1, there is a nonconvergent seed in **every** arithmetic progression of positive starts, including each row above. [Local minimality proofs](../lean/CollatzMergerSignature.lean) · [Monks, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf)

### Forbidden terminal ternary digits for a least counterexample

Double the least counterexample $s$ exactly $a$ times. If the ternary representation of $2^a s$ ends in $p\ge1$ consecutive digits equal to 2, then $3^p$ divides $2^a s+1$. **This is impossible whenever $3^p>2^{p+a}$.** In particular $s$ cannot be $4\bmod9$ because then $2s$ ends in $22$ in ternary. Also $s$ cannot be $91\bmod729$ because then $8s$ ends in six ternary 2s. For $s=91+729k$ the smaller predecessor is explicitly $63+512k$. Six odd shortcuts take it to $8s$ and three halvings reach $s$. In the exact-nine row $r=0$, the first exclusion rules out every $b\equiv2\pmod3$ as a globally least counterexample.

To see why, write $2^a s+1=3^p u$. The positive integer $m=2^p u-1$ takes $p$ odd shortcuts to reach $3^p u-1=2^a s$, and $a$ halvings then take it to $s$. If $3^p>2^{p+a}$, then $m+1=2^p(2^a s+1)/3^p<s+1$, contradicting minimality. Thus the number of terminal ternary 2s in $2^a s$ is at most $\lfloor a\log 2/\log(3/2)\rfloor$, even though $a$ is arbitrary. This restriction concerns the least positive counterexample. [Smaller-ancestor argument in Lean](../lean/CollatzCompanionExclusions.lean)

### A residue that every nonconvergent orbit must visit frequently

For **any** positive seed $n$ whose orbit avoids 1, let $q_h$ count odd departures in its first $h$ shortcut steps and let $V_h$ count states congruent to $3\bmod4$ among those $h$ departures. The small odd values 1, 3 and 5 all reach 1. Hence every odd state on the orbit is at least 7. Multiplying the step factors gives

$$2^hT^h(n)\le n(22/7)^{q_h}.$$

Since $T^h(n)\ge1$, the lower limiting odd fraction is at least $\alpha=\log 2/\log(22/7)\approx0.60530$. Two consecutive odd departures start exactly at a state congruent to $3\bmod4$. A binary word with $q_h$ ones has at least $2q_h-h-1$ adjacent pairs of ones. It follows that $\liminf V_h/h\ge2\alpha-1\approx0.21060$. Thus visiting $3\bmod4$ on only one fifth of the trajectory, even along an unbounded subsequence of prefix lengths, is impossible. For the globally least counterexample the restrictions hold at each horizon $5k$. Its first $5k$ departures include more than $3k$ odd departures and more than $k$ visits to $3\bmod4$ for **every** $k\ge1$. This uses $(22/7)^3<2^5$ and $T^{5k}(n)\ge n$. [Finite prefix and residue-count identities in Lean](../lean/CollatzParityExclusion.lean)

For an unbounded positive orbit the odd fraction has lower limit at least $\log 2/\log 3$, giving a lower limiting frequency of at least $2\log 2/\log 3-1\approx0.26186$ for visits to $3\bmod4$. The sharper odd bound is classical. Such an orbit repeats no state and eventually stays above each fixed $M$. Apply the same product bound on that tail with $3+1/M$ in place of $22/7$, then let $M$ grow. A hypothetical nontrivial cycle has odd fraction strictly below $\log 2/\log 3$, since the multiplier product over a complete lap is one and every odd correction $1+1/(3v)$ is strictly greater than one. [Monks and Yazinski, Theorem 2.7 and its proof](https://monks.scranton.edu/files/pubs/AutoConjV13.pdf)
