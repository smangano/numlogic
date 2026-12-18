# Minimum seeds and ternary histories

For either surviving map $F$, let $m_F(t)$ be the least integer $x>1$ with $F^j(x)\ge x$ through shortcut clock $t$. [Lean proves](../lean/CollatzMinimumSeed.lean) that escaping every fixed seed cap is equivalent to convergence of every positive input. **The unrestricted bound remains open.** The following results use individual finite segments, with no random trajectory assumption.

**A longer correspondence.** A gap counts shortcut clocks from one odd input to the next. Pair odd inputs by $\phi(x)=3x-2$. As long as the gaps are 1 and 2, the two paths keep that pairing at odd inputs. The minimum-seed bounds for this short-gap subsystem are equivalent, including all ternary residue classes on the $G$ side. A way to include starts outside the image of the pairing is $G(2x-3)=\phi(x)$ for odd $x>1$. In [the exact transfer](../lean/CollatzShortConjugacy.lean), survival from $2x-3$ for $t+1$ short clocks means that $T$ from $x$ avoids the long-gap row for $t$ input clocks and $3T^i(x)\ge2x-1$ for $0\le i\le t$.

At the first long gap, the paired paths have opposite parity after three clocks. Some return to the pairing. For every $k\ge0$, the following gap blocks have the same total duration $3k+5$.

$$
 T:\ (4,\underbrace{3,\ldots,3}_{k},1)
 \qquad\longleftrightarrow\qquad
 G:\ (3,\underbrace{3,\ldots,3}_{k},2).
$$

Inside this block the corresponding odd values satisfy $Y=6x-1$. At its end they satisfy $Y=3x-2$ again. The two machines can have different minima inside a block.

**Ternary information on a single path.** Write $y_i$ for the odd states, $a_i$ for the gaps, $S_i=\sum_{j<i}a_j$ and $M_i=3^i/2^{S_i}$. Each step satisfies $2^{a_i}y_{i+1}=3y_i+c_i$, with $c_i=5$ for $G$ at gap 1 and $c_i=1$ otherwise. The last $k$ gaps determine the endpoint modulo $3^k$. For short $T$ gaps, [the converse holds](../lean/CollatzTernaryHistory.lean). The last trit gives the last gap, then division by 3 reveals the preceding state one trit less precisely. At paired endpoints one extra trit on $G$ conveys exactly the same information.

For a segment of distinct odd states, let $N(H)$ count visits below $H$. A visit below $3^k$ is determined by its $k$-gap history, apart from the first $k$ indices. Counting possible histories bounds the logarithm of the support, also called order-zero Rényi entropy. In the paired family the two states of the gap automaton have transition counts $((2,1),(1,1))$. Squaring this matrix sends $(8,5)$ to $(55,34)\le7(8,5)$, including room to count partial blocks. For arbitrary gaps, [a second proof](../lean/CollatzGapOccupancy.lean) weights binary parities by 3 and 2. Each visit below $2^w$ either completes $k$ gaps quickly, maps to a smaller visit below $6\cdot3^k$, or lies in the last $k$ positions. Recursing on the smaller visits gives the third row.

| Allowed gaps | Lean bound $N(B^m)\le 2A^m$ | Critical exponent $\log_A B$ |
| --- | --- | ---: |
| Any two fixed positive gap sizes | $A=2,\ B=3$ | 1.58496 |
| Short gaps and the paired blocks above, including partial blocks | $A=7,\ B=9$ | 1.12915 |
| All positive gaps on either machine | $A=2^{491},\ B=2^{512}$ | 1.04277 |

**The growing lower bound.** Suppose all odd states are distinct and stay at least as high as $x=y_0$. Select any $r$ different indices with $M_i\le U$. [The finite inequality](../lean/CollatzSeedBound.lean) gives, for $2A^m<r$,

$$
 B^m \le 2U\max\{x,B^L+1\}, \qquad L=10,\ 22,\ 24
$$

respectively. Indeed, one selected state must reach $B^m$. The [reciprocal-sum proof](../lean/CollatzGapCorrection.lean) controls the accumulated additive error at every index. High states cost a convergent geometric series. At low states the factors are at most $(y_i+2)/y_i$ and telescope when the distinct odd inputs are sorted. The constants are conservative, especially $B^L=2^{12288}$ for arbitrary gaps.

It follows that **the minimum seed over such segments tends to infinity with $r$** if $U=K r^\beta$ for fixed $K$ and nonnegative rational $\beta<\log_A B$. The Lean version clears denominators by raising to an integer power. The selected indices can be arbitrarily far apart. In particular, if the unrestricted bound fails, [remaining_cases](../lean/CollatzMinimumSeed.lean) produces a no-drop path above 1 that either repeats or, for every $\beta<512/491$ as above and every fixed $K$, eventually has fewer than $r$ indices anywhere with $M_i\le K r^\beta$.

**A linear bound that permits repeats.** If $1\le M_i\le2$ for **every** prefix through $n\ge26{,}244$ complete gaps, then [Lean proves](../lean/CollatzBalancedGaps.lean) $n<108x$ on either machine. No distinctness or initial height assumption is needed. The normalized height $y_i/M_i$ increases by $c_i/(3M_i)$ per gap, giving $x+i/6\le y_i\le 2x+10i/3$. The band forces all gaps to be 1 or 2. For $k=3^m$, $m\ge6$, and $n\ge36k$, suppose $x\le k$. The first $k+1$ odd states are below $6k$ and the last reaches at least $6k$. A repeat in the initial part would trap the orbit there. Distinctness would put $k+1$ visits below $3^{m+2}$, where the ternary bound allows at most $2\cdot 2^{m+2}\le k$. Thus $x>k$. Choosing the largest such $k$ gives the result for every $n$ in range.

This band selects exactly one gap word at each length, with $S_i=\lfloor\log_2(3^i)\rfloor$. Every finite word of that form occurs. With $C_0=0$ and $C_{i+1}=3C_i+2^{S_i}$, solve $3^n x+C_n\equiv2^{S_n}\pmod{2^{S_n+1}}$ for the least positive $T$ seed. The congruence makes the endpoint odd. Working back through the powers of two forces all the specified gaps. Pairing by $3x-2$ gives a $G$ realization. At $n=26{,}244$ the exact check found a 41,595-bit least $T$ seed. This construction and the next counting comparison are arguments outside Lean.

**A widening band, also allowing repeats.** [The widening theorem](../lean/CollatzBalancedGaps.lean) allows arbitrary positive gaps. For every $U=16^m$ with $m\ge9$ it gives

$$
 n\ge9U^{26},\qquad 1\le M_i\le U\quad(0\le i\le n)
 \quad\Longrightarrow\quad x>U^{24}.
$$

Indeed, $x+i/(3U)\le y_i\le U(x+5i/3)$. If $x\le U^{24}$, the first $U^{24}+1$ odd states are below $3U^{25}$ and the final one reaches that height. Thus the initial states are all distinct. The unrestricted visit estimate with $w=100m+2$ and $k=63m-1$ allows at most $U^{24}$ distinct visits below $2^w=4U^{25}$, a contradiction. This gives a growing seed bound even for many different gap words at each length. The starting scale $U=16^9$ makes the theorem asymptotic in practice.

**Why counting alone leaves a gap.** Consider $2h$ short gaps with exactly $h$ of each kind and at least as many ones as twos in every prefix. There are $\binom{2h}{h}/(h+1)$ such words, giving one bit per gap in the limit. Every prefix has $S_i\le3i/2$ and hence $M_i\ge(3/\sqrt8)^i$. Among any $r$ distinct indices one is at least $r-1$. Thus $r$ is bounded whenever all selected multipliers are at most $K r^\beta$, for any fixed $K,\beta$. Every finite word here is realizable by the parity bijection, including a final odd bit. Each has arbitrarily high lifts with distinct odd states since the affine functions for different indices have different slopes. These words have the full exponential rate of the binary gap language and are distinguishable in ternary. Whether a **fixed small positive integer** can continue indefinitely remains the missing arithmetic question.

Long blocks introduce an additional obstruction. Put $x=49{,}617{,}665{,}019+2^{36}h$. [A simultaneous merger](../lean/CollatzPairedCollision.lean) sends $x,x+4$ to the same $T$ endpoint after 35 shortcuts and sends $\phi(x),\phi(x+4)$ to the same $G$ endpoint. All four paths stay strictly above their starts through the merger. The larger member of either pair can never be the minimum survivor at any horizon. The same exclusion holds for the larger of the two $G$ predecessors $2x-3,2x+5$.

Run [the exact checks](../experiments/CollatzMinimumSeed.py) with `python3 experiments/CollatzMinimumSeed.py`. The table uses **complete odd gaps**, which differ from the shortcut horizon in $m_F(t)$. Rank is the largest $r$ for which at least $r$ of the multipliers $M_1,\ldots,M_n$ are at most $r^{26/25}$. It can fall when the minimizing seed changes.

| Gaps $n$ | Least $T$ seed | Rank | Least $G$ seed | Rank |
| ---: | ---: | ---: | ---: | ---: |
| 50 | 703 | 46 | 3,915 | 49 |
| 100 | 270,271 | 16 | 36,219 | 17 |
| 140 | 1,126,015 | 28 | 1,703,675 | 96 |
