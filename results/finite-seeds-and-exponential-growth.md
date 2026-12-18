# Finite seeds and exponential growth

Take either of the two maps above. Let $y_i=F^i(x)$ and let $s_i$ count the odd inputs before clock $i$. Write $c_i=0$ on even inputs and $1$ or $5$ for the additive numerator on odd inputs. Define

$$
 z_i=2^i3^{i-s_i},\qquad v_i=z_i y_i,\qquad b_i=z_i c_i.
$$

Then $v_{i+1}=3v_i+b_i$ and $2^i$ divides $v_i$. For an integer polynomial $P$ of the forward shift, put $W(P)=\sum_j |p_j|6^j$. If $P\ne0$ annihilates $b$ at indices $0,\ldots,N-1$ and $W(P)x<2^N$, then [Lean proves](../lean/CollatzHankelGrowth.lean) $3y_N\le5W(P)$. The key use of the zero tail is that the same small $x$ works at every precision. The integer $(P(E)v)_0$ must be divisible by $2^N$ and have absolute value less than $2^N$, so it vanishes.

**Unrestricted coefficients.** If $x<2^w$ and the first $n$ terms of $b$ admit a homogeneous rational linear recurrence of order $r$, then

$$
 n<16r+3+w\quad\text{or}\quad y_n<2^{18r+5}.
$$

Thus $y_n\ge2^{\lfloor n/k\rfloor}$ implies $n<(18r+5)k+w$ for every positive integer $k$. The coefficients may change with $n$. Sublinear order along any unbounded subsequence of horizons excludes sustained exponential growth. It remains open whether every positive seed admits such a subsequence. High order can persist well past the last input bit. For example, [Lean proves](../lean/CollatzRankExample.lean) that $x=2^{2k}-1$ on $T$ has order at least $2k$ through $3k$ clocks for $k>0$, with $y_i^3\ge x^3(9/8)^i$ throughout. The seed varies in this construction.

**Outside Lean.** The [research note](../output/pdf/zero-tail-growth.pdf) uses the Subspace Theorem to show that at most a fixed number of even inputs in $n$ steps forces $x\ge2^{(1-\epsilon)n}$ for each $\epsilon>0$ and large enough $n$. [Lean checks](../lean/CollatzSparseEvens.lean) the two-machine identity and the deductions from the explicit number-theoretic hypothesis `Separation`. Every fixed seed has a growing number of even inputs in $[a,2a)$. A separate paper proof covers arbitrary gaps between periodic intervals. On a nonrepeating orbit, a fixed number of disjoint periodic intervals with total period length $o(n)$ can cover at most $(1-1/\log_2 3)n+o(n)$ of the first $n$ parities. For constant-parity intervals the result permits repeated states, so the number of parity changes in $[a,2a)$ also tends to infinity.

**An unresolved special case.** Require each aligned pair of consecutive odd gaps to be $(1,2)$ or $(2,1)$. Every sum of at most seven boundary states $w_i$ on an infinite path determines its index multiset. The paper's counting argument gives $w_0\ge121464$. The [two-radix analysis](five-pascal-rows-and-two-radices.md) below strengthens this through an ordering constraint.
