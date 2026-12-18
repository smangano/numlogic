# The 7/13 return test

Put $r=8k+5$. Starting at the crest $3^r-1$, the first three shortcut inputs are even, odd, even. The next state is

$$X(k)=(3^{8k+6}-1)/8.$$

Write $b_j$ for the number of odd inputs in the first $j$ shortcuts from $X(k)$ and $w$ for its bit length. The question is whether some $1\le j\le w$ has $13b_j\le7j$. Equality counts as a return. Write $\tau(k)$ for the first such positive time without the width restriction, or infinity if none exists.

**Why this matters for descent.** The [tilted record theorem](../lean/CollatzTiltedRecord.lean) applies to every $r\ge13$. If the crest stays at least $2^r-1$ for $5r$ steps, take the last minimum $t$ of $13s_t-7t$ in that window, with $s_t$ counting odd inputs from the crest. The state there is the odd integer

$$x=2\left\lfloor\frac{4\cdot3^m+2^t}{8\cdot2^t}\right\rfloor+1,\qquad m=r+s_t.$$

The [carry proof](../lean/CollatzTiltedCarry.lean) bounds the ordinary normalized error by $7463/6005<5/4$. Comparing the record with the first even step bounds the contribution of the initial minus one by $1/2$. These estimates force the displayed rounding. The [width proof](../lean/CollatzTiltedWidth.lean) gives $t<4r$ and $r\le\operatorname{bits}(x)\le5r-t$. Every positive prefix up to that width must have odd fraction strictly greater than $7/13$. When $t=3$ in our progression, $x=X(k)$. A return excludes this choice of record. Later records still need separate control.

**A uniform bound on exceptions.** In any $8192^n$ consecutive parameters starting at $a\ge2n$, at most $7883^n$ miss the width deadline. For arbitrary $a$ the allowance increases by at most $2n$. These [Lean bounds](../lean/CollatzTiltedDensity.lean) imply density zero for misses, uniformly in the interval start, by covering arbitrary intervals with blocks of the next larger size.

The key identity is that changing $k$ to $k+2^t$ changes $X$ by an odd multiple of $2^{t+2}$. The two trajectories have the same first $t+2$ decisions and opposite next decisions. The first two decisions are always odd. Weighting each odd step by seven and each even step by six gives total weight $49\cdot13^t$ at time $t+2$ across any $2^t$ consecutive parameters. For $t=13n$, a miss with $k\ge2n$ must have at least $7n+2$ odds by that time. Each costs at least $49(7^7 6^6)^n$, and $13^{13}/(7^7 6^6)<7883$.

**An infinite family with a pointwise guarantee.** For every $k\ge2$ having at most two ones in its lowest 2,290 binary positions, [Lean proves](../lean/CollatzTiltedSparse.lean) $\tau(k)\le\min(w,2292)$. All higher bits are free. The [kernel-checked certificate](../lean/CollatzTiltedChecks.lean) uses the fact that a return at $j$ survives every change to the parameter above its lowest $j-2$ bits. Since $\tau(0)=91$, only 89 choices for the first set bit can change this return. For each choice the next search stops at its own return time minus two. This leaves 4,892 pairs to check. Small parameters have their own deadline check.

**What the finite calculations establish.** The [Python certificate](../experiments/CollatzTiltedSparse.py) extends the argument to at most three ones in the low 3,729 bits, or at most three zeros in the low 3,349 bits. The respective return bounds are 3,731 and 3,351. Only $k=0,1$ miss the deadline in the first family and none do in the second. The three-bit certificates use exact Python arithmetic and are separate from the Lean proof. An independent [scan](../experiments/CollatzTiltedFamily.py) of $0\le k<2^{20}$ found just two misses. At $r=5$ the width is 7 and the first return is 91. At $r=13$ the width is 20 and the first return is 23. Both misses are also proved in Lean.

**The remaining gap.** The same pairing [forces a delay](../lean/CollatzTiltedDelay.lean) in every block of $2^t$ parameters. Some member begins with $t+2$ consecutive odd steps, hence cannot return before $\lceil13(t+2)/7\rceil$. No fixed lookahead suffices. The density estimate still permits infinitely many exceptions. A proof for the entire progression would have to control the continuation once all free binary digits of the individual parameter have been consumed.
