# Positive rational Collatz cycles that pass every two-sided spacing test

The [spacing test](cycle-languages-and-rotations.md) compares two positions on a proposed positive integer cycle. If their next $\ell$ shortcut parity bits agree and their preceding common parity word contains $r$ ones, their values agree modulo $2^\ell3^r$. Two distinct integer values must therefore be at least $2^\ell3^r$ apart. The test excluded all 56 of the least rotation-symmetric block orders in the earlier 65-step experiment.

**Theorem (paper proof).** There are infinitely many primitive positive **nonintegral rational** cycles of the ordinary shortcut map with all of the following properties.

- Each is built from the two blocks $A=110$ and $B=10$, with a number of switches growing at least linearly in the period $K$.
- Writing $S$ for the number of odd steps, the total logarithmic contraction $\gamma=K\log 2-S\log 3$ is positive and $O(1/K)$. Thus $K/S$ tends to $\log_2 3$ from above.
- For every pair of distinct positions, take the *longest* common future and past, read cyclically. Uniformly over all such pairs, $|x_i-x_j|/(2^\ell3^r)$ tends to infinity along the constructed cycles. This includes positions inside the blocks.

Thus the necessary spacing inequalities can all hold with arbitrarily large slack while the full integer cycle test fails. The construction also defeats any test that groups positions sharing specified windows and compares their total spread with $(q-1)2^\ell3^r$ for $q$ positions. Sorting those positions and adding the pairwise inequalities gives that group inequality.

## 1. Constructing the candidate words

Bits are in trajectory order. The even step is $x/2$ and the odd step is $(3x+1)/2$. On rationals with odd denominator, the parity is the parity of the numerator in lowest terms. One complete nonempty word with $S>0$ has affine map $(3^Sx+C)/2^K$, with $C>0$. If $D=2^K-3^S>0$, it has a positive fixed point $C/D$. Each cyclic rotation has the same denominator $D$, coprime to 6. If a rotation begins with bit $b$, then $C$ is even for $b=0$ and odd for $b=1$: the contribution of an initial odd step is odd and all later contributions are even. Moving the first step to the end sends one rational fixed point to the next, so these points really follow the prescribed parities. [Böhm and Sontacchi's cycle formula](https://www.bdim.eu/item?id=RLINA_1978_8_64_3_260_0)

Use two types of longer blocks. Each has 17 parity bits and two possible spellings.

| Type | Spelling | Odd steps | Affine slope |
| --- | --- | ---: | ---: |
| Expanding | $(AB\text{ or }BA)A^4$ | 11 | $\lambda=3^{11}/2^{17}>1$ |
| Contracting | $(AB\text{ or }BA)A^2B^3$ | 10 | $\mu=3^{10}/2^{17}<1$ |

Concatenate $m$ expanding blocks followed by $n$ contracting blocks. Every choice of the $m+n$ spellings gives a distinct rooted word. Each contains at least one switch of $A,B$ within each 17-bit block. No two parity zeros are consecutive. All words have $K=17(m+n)$ and $S=11m+10n$.

Set $\alpha=-\log\mu/\log\lambda$. It is positive and irrational: a positive rational value $m/n$ would imply $3^{11m+10n}=2^{17(m+n)}$. Take the infinitely many continued fraction convergents $m/n$ from below. Then $0<n\alpha-m<1/n$. Since $m/n\to\alpha$, we get

$$
0<\gamma=(n\alpha-m)\log\lambda=O(K^{-1}).
$$

In the rest of the proof constants are independent of $K$, the chosen spellings, and the pair of positions. The notation $\gtrsim$ means at least a positive constant times the expression on the right. Logs without subscripts are natural.

## 2. Locating the low states

Let $x_0$ be the boundary just before the expanding phase. Each 17-bit block has map $x\mapsto a x+b$ with $a=\lambda$ or $\mu$ and $0<b_*\le b\le B$ for fixed constants. Around the entire word the multiplier is $e^{-\gamma}$ and the offset is at least the last block's offset. Thus

$$
x_0\ge \frac{b_*}{1-e^{-\gamma}}\gtrsim K.
$$

After $i$ expanding blocks the boundary height is at least $\lambda^i x_0$. Going backward $j$ blocks from $x_0$ into the contracting phase gives a boundary height at least $\mu^{-j}(x_0-B/(1-\mu))$. For large $K$, all contracting boundaries exceed $B/(1-\mu)$ and strictly decrease in forward time. The expanding boundaries strictly increase. The finitely many prefixes of the four spellings have positive slopes and bounded offsets. Within each block all heights are therefore within fixed positive multiplicative factors of its boundary height, uniformly once $x_0$ is large. Three conclusions follow.

1. The minimum height of the whole cycle is $\gtrsim K$.
2. For each fixed $Q>1$ all positions of height at most $2K^Q$ lie in a deterministic window of $O_Q(\log K)$ bit positions on either side of $x_0$. Indeed the two geometric lower bounds exceed $2K^Q$ after $O_Q(\log K)$ blocks, allowing for the constant distortion within a block.
3. Two positions of height at least $K^Q$ can be joined by one forward cyclic arc of length at most $K$ on which every state is $\gtrsim K^Q$. For positions in the same phase take the portion between them in that phase. For different phases take the portion passing through their high common boundary. Monotonicity at block boundaries gives the claim, up to the same fixed distortion.

## 3. Bounding equal parity windows

Choose the two spellings of each block independently with probability $1/2$. The two alternatives for the first five bits are $11010$ and $10110$, so precisely columns 1 and 2, numbered from zero, vary with the choice. All other columns are predetermined by the phase.

Fix two distinct starting positions and a comparison length $h<K$. The probability that the two forward bit strings of length $h$ agree is at most $2^{-\lfloor h/17\rfloor/2}$. To prove this, distinguish two shifts.

- If the shift is nonzero modulo 17, some varying column is aligned with a fixed column. This holds because the set $\{1,2\}$ is not invariant under any nonzero shift modulo 17. Each occurrence of that varying column in the first string specifies the value of a different independent coin. There are at least $\lfloor h/17\rfloor$ such coins.
- If the shift is zero modulo 17, it is a nonzero shift $t$ of the $m+n$ blocks. Comparing column 1 requires equality of coins at $j$ and $j+t$ for at least $\lfloor h/17\rfloor$ distinct sources $j$. These directed edges are a subset of the cycles of the permutation $j\mapsto j+t$. A path with $e$ edges imposes $e$ independent equalities. A full cycle imposes $e-1\ge e/2$, since it has at least two edges. The same bound holds for a two-cycle whose two directed edges express the same equality.

This argument permits overlapping strings and crossings of the periodic seam. Comparing two past strings of length $h$ is the same test with both starting positions moved back by $h$.

Take $h=\lceil204\log_2 K\rceil$. A union bound over all pairs shows that with probability tending to one no two distinct positions have that many equal future bits or past bits. Consequently $2^\ell3^r\le 6^h\le K^P$ at every pair for some fixed $P$, for instance $P=530$ for large $K$. In particular the word is primitive.

Now fix $Q=P+20$ and the deterministic window from Section 2 for this $Q$. It contains $O(\log K)$ positions. Take $h'=\lceil204\log_2\log K\rceil$ and repeat the union bound over pairs of positions in this window, forward and backward. With probability tending to one they satisfy $2^\ell3^r\le 6^{h'}\le(\log K)^P$. The windows compared may extend beyond the deterministic set. Only their two endpoints being tested need to belong to it. Both the global and local conclusions therefore hold for a fraction $1-o(1)$ of all words.

## 4. Comparing actual orbit heights

For a forward arc of $d\ge1$ steps and $s$ odd inputs, its endpoints satisfy

$$
\log(x_{\rm end}/x_{\rm start})
=s\log3-d\log2+\sum_{\rm odd\ inputs\ } \log(1+1/(3x)).
$$

If every state on the arc is at least $H$, the sum is between zero and $d/(3H)$. For all integers $s$ and all $d\ge1$ we have

$$
|s\log3-d\log2|\ \ge\ \frac{\log 3}{1200}\,d^{-13.3}.
$$

This is the only Diophantine approximation estimate required. It applies to arcs of either slope. [Lagarias, *Ternary expansions of powers of 2*, Lemma 2.2(i)](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/135390/jlms0562.pdf?sequence=1#page=10)

Choose a word satisfying both window bounds. Write $x\le y$ for the states at distinct positions. The elementary inequality $y-x\ge x|\log(y/x)|$ turns log separation into ordinary separation.

- **Both high.** If $x\ge K^Q$, take the high arc from Section 2. Its error is $O(K^{1-Q})$, smaller than half the Diophantine lower bound for large $K$. Hence $y-x\gtrsim K^{Q-13.3}$. Dividing by the global window bound $K^P$ still gives a quantity tending to infinity.
- **One low, one high.** If $x<K^Q$ and $y>2K^Q$, then $y-x>K^Q$. Again the global window bound suffices.
- **Both near the low boundary.** In every remaining case both positions are in the deterministic $O(\log K)$ window. Join them by the forward arc inside that circular window, reversing the choice of start and end when necessary. Its length is $O(\log K)$ and its states are all $\gtrsim K$. The error is $O((\log K)/K)$, while the linear form has magnitude $\gtrsim(\log K)^{-13.3}$. Therefore $y-x\gtrsim K/(\log K)^{13.3}$. Division by the local window bound leaves at least a constant times $K/(\log K)^{P+13.3}$.

All lower bounds are uniform in the positions. This establishes the desired spacing for every pair simultaneously, with a margin tending to infinity. The two phases are important: they place every low pair in a short part of the word where the common windows are far shorter than the global allowance.

## 5. Ensuring nonintegrality

Multiplying step ratios around the cycle gives $\gamma=\sum_{\rm odd}\log(1+1/(3x))\le K/(3x_{\min})$. Applying the preceding logarithm bound at $(K,S)$ gives $x_{\min}=O(K^{14.3})$. If any state is integral, then iterating the ordinary integer map makes the whole cycle integral. Its minimum is then one of only $O(K^{14.3})$ positive integers. Each integer minimum determines one forward orbit and at most $K$ rooted length-$K$ cycle words. Hence at most $O(K^{15.3})$ words under consideration can be integral. Among $2^{m+n}=2^{K/17}$ distinct spellings, a fraction tending to one already passes the spacing tests. Removing the polynomially many possible integral words leaves nonintegral examples at every sufficiently large selected period. This proves the theorem.

There is also a direct check that at least half of the candidates are nonintegral. Toggle just the first block's $AB$ to $BA$ or vice versa. These two five-bit prefixes have offsets 23 and 29. The common suffix multiplies their difference by $3^{S-3}$. The two complete numerators therefore differ by $6\cdot3^{S-3}$ in absolute value. Since $D$ is coprime to 6 and is 5 or 7 modulo 8, it cannot divide both. Pairing spellings proves the claim without the counting bound.

The proof establishes existence over an explicitly specified finite collection at each selected period. The integer Collatz conjecture remains open. Even when all gaps between odd visits are 1 or 2 and the total slope is arbitrarily close to one, nonintegral cycles can satisfy every spacing inequality used here.

## Finite evidence and proof status

The exact stress check tried 15 near-critical examples plus the integer cycle through 1 and a small rational control. For each proposed word it compared positions within 32 steps of the chosen cut, using windows of at most 32 bits in each direction. Every one of the 15 examples furnished a violating pair. In the longest word, $K=427{,}737$ and $S=269{,}872$, the positions 32 and 427,735 had normalized spacing less than $2^{-9}$. This example uses exactly the expanding and contracting blocks from Section 1. The asymptotic proof establishes that undetected choices exist at sufficiently large selected periods. The computation did not identify a particular such cycle. Run **python3 -B experiments/CollatzCycleSpacingStress.py** to reproduce the finite results. [Exact stress program](../experiments/CollatzCycleSpacingStress.py)

Lean checks the necessary integer spacing inequality on actual parity paths and the numerical comparisons in the companion 886-step example. The probabilistic construction and the two class theorems are paper proofs. The companion note also shows that reorganizing the **same inventory of 17-bit blocks** into a balanced sequence of expanding and contracting types forces a detectable pair. A previous working paper obtains a related integer-gap inequality for particular shifts through matched runs of valuation labels. [Lean spacing proof](../lean/CollatzCycleSpacing.lean) · [Same-inventory comparison](cycle-spacing-crowding.md#the-same-blocks-can-give-opposite-test-outcomes) · [Weaver, Mahler and Wren, working paper, Theorem 7](https://rstation.ai/problems/collatz/papers/22/v2)
