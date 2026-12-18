# What one Collatz block can promise the next

Use the shortcut map $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs. Fix the lowest $t$ input bits. They fix the first $t$ parities, including the number $s$ of odd inputs. If the next $h$ seed bits are also read, they determine the next $h$ parities on the **same** orbit. Under a fixed first block, these $2^h$ choices give each length-$h$ parity word exactly once. This follows from the Terras–Everett parity bijection at both widths $t$ and $t+h$. Here descent always means falling strictly below the **original** seed. [Finite parity bijection in Lean](../lean/CollatzDescent.lean) · [Rozier's statement of the classical theorem](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf#page=2)

## A guarantee on the actual continuation

Let $x>1$. If the first block has $s$ odd inputs and the next block has $j$, then

$$8(s+j)\le5(t+h),\qquad t+h>0$$

guarantees that the orbit drops below $x$ by time $t+h$. In particular, after **any** $t\ge1$ initial steps, at most half odd inputs in the next $3t$ steps guarantee descent by time $4t$. Even if the first $t$ inputs were all odd, the combined odd count is then at most $5t/2$. Thus on any orbit that never drops below its start, **every** interval of input times $[t,4t)$ must have a strict odd majority. At least half the refinements of every low block pass the descent test, since at least half of all length-$3t$ binary words have no more ones than zeros.

For the proof when $x\ge32$, suppose the orbit stayed at or above $x$. At an odd input $y\ge32$ the step multiplies by $(3+1/y)/2\le(97/32)/2$, and an even step halves. Since $(97/32)^5<2^8$, the terminal ratio is strictly less than one under the stated count if there is an odd step. A nonempty all-even block already drops on the first step. For $2\le x<32$ it suffices to check the prefixes up to the first descent of each of these thirty seeds. [Lean proof of the count test and the small cases](../lean/CollatzBlockHandoffBudget.lean)

**Example.** The first two steps from 39 rise to 59 and 89. The next six inputs are 89, 134, 67, 101, 152, and 76. Three are odd. The eighth step reaches 38, the first value below 39. For every $q\ge0$, the same two blocks take $39+256q$ to $38+243q$ at time eight without an earlier drop. In particular the first block can transmit the signed integer $8s-5t$ and the next block can add $8j-5h$. A nonpositive total certifies progress relative to the original start, even when the first total was positive. [Checked family](../lean/CollatzBlockHandoffBudget.lean)

## The earliest endpoint at which any continuation can descend

Fix a low block $a\bmod 2^t$ and let $s$ be its odd count. At a proposed endpoint $t+h$ there exist arbitrarily large seeds with these low bits that have descended **at that endpoint** exactly when

$$3^s<2^{t+h}.$$

Indeed $T^t(x)\ge 3^s x/2^t$, and no further step can reduce the state by more than a factor of two. Conversely write $x=a+2^t q$, so the actual boundary state is $T^t(a)+3^s q$. Since $3^s$ is odd, one residue for $q\bmod 2^h$ makes that state divisible by $2^h$. If the actual next bits take that value, the next $h$ steps are halvings. As the remaining quotient increases by one, the seed increases by $2^{t+h}$ and the endpoint by $3^s$. Hence all sufficiently large seeds with that extension descend. [Lean proof of both directions](../lean/CollatzBlockHandoff.lean)

If all $t$ initial inputs are odd, the orbit rises throughout that block. Its earliest possible **first** descent across all completions is therefore exactly $\lfloor t\log_2 3\rfloor+1$. For $t=3$, 23 attains the five-step minimum along $23,35,53,80,40,20$. This extremal construction identifies a particular extension. The count test above accepts many different continuations.

## How long a second block usually needs

Here “fraction” always gives equal weight to the $2^h$ ways to append $h$ seed bits above a fixed $t$-bit prefix. Call a refinement successful at the endpoint if **every positive seed** with those $t+h$ bits ends below its own start at time $n=t+h$. Let $p$ be the fraction of successful refinements. Put $J\sim\mathrm{Binomial}(h,1/2)$ and $M=3^{s+J}/2^n$. The probability notation counts words exactly. The following finite bounds keep the additive terms in the orbit:

$$\Pr(M\le1/2)-2(3/4)^n-2^{-h}\ \le\ p\ \le\ \Pr(M<1).$$

To prove this, write the affine action of a full word as $x\mapsto Mx+B$. Its offset satisfies $0\le B\le(3/2)^n-1$, as follows by applying the affine branches in order starting at zero and taking the odd branch to maximize each step. Rozier and Terracol give the sharper bound using just the number of odd steps. Thus $M\ge1$ rules out descent at the endpoint. If $M\le1/2$, every seed $x\ge 2(3/2)^n$ descends there. The least nonnegative representatives of the refinements are $a+2^t q$, $0\le q<2^h$, with $0\le a<2^t$. At most $2(3/2)^n/2^t+1$ of those lie below the height threshold. Discarding them and dividing by $2^h$ gives the lower bound, without assuming any independence between height and odd count. [Lean bound for the actual endpoint](../lean/CollatzBlockHandoffOffset.lean) · [Rozier and Terracol, Theorem 2.2](https://arxiv.org/html/2502.00948v1#S2)

**Sharp worst-case threshold.** Write $L=\log_2 3$ and take $h=\lceil ct\rceil$ for fixed $c>0$. As $t$ increases, the transition is at

$$c_*=\frac{L-1}{1-L/2}=2.818841679\ldots.$$

- For $c>c_*$, uniformly in the first $t$ bits, all but an exponentially small fraction of refinements force **endpoint descent for every positive lift**.
- For $0<c<c_*$, take the first $t$ parities all odd. All but an exponentially small fraction of refinements admit **no descent anywhere up to that time**, for any positive lift.
- At $c=c_*$ the all-odd first block has endpoint success fraction tending to $1/2$.

For the first claim use $s\le t$. Even in the worst case $s=t$, the log multiplier at $J=h/2$ is $(L-1)t-(1-L/2)h$. For $c>c_*$ this is negative by a margin proportional to $t$. To violate $M\le1/2$ the binomial count must deviate above its mean by a positive multiple of $t$, which has exponentially small probability by the binomial tail bound. The two height errors in the finite estimate also decay exponentially.

For the second claim the same log multiplier has a positive margin $\eta t$ at **every** suffix length $0\le r\le h$ for sufficiently large $t$, for some $\eta>0$ depending only on $c$. To drop at time $t+r$ the actual multiplier must be below one, since its offset is nonnegative. Thus the count in those $r$ steps must be below $r/2-\eta t/L$. The binomial lower tail is at most $\exp[-2(\eta t/L)^2/h]$ for each $r\ge1$. Summing over at most $h$ possible times preserves exponential decay. The first $t$ steps themselves rise. At equality $c=c_*$, rounding $h$ changes the log multiplier at the mean by only a bounded amount. Both binomial cutoffs in the finite estimate are within a constant of the mean, whose largest atom is $O(h^{-1/2})$. Symmetry then gives the stated limit.

The finite descent rules and affine bounds are checked in Lean. The counting estimate and the threshold are paper deductions from those facts and the classical parity bijection. A fixed seed supplies only one sequence of future bits. Nothing here forces its continuation to enter the large set of successful refinements. In particular the threshold does not bound the descent time of the pure Mersenne seed $2^t-1$.
