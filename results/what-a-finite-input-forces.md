# What a finite input forces

Let $s_t(y)$ count the odd inputs in the first $t$ shortcut steps from $y$, and let $M_t(y)=3^{s_t(y)}/2^t$. [CollatzZeroTail.lean](../lean/CollatzZeroTail.lean) proves the following statements for an individual orbit from $x$ with no repeated state.

* $M_t(x)$ tends to infinity. This holds even along arbitrarily sparse subsequences of times.
* For **each** $w\ge485$ with $2x<2^w$, the orbit visits a $w$-bit integer $y$ such that, with $m=\lceil w/5\rceil$ and $C_m=27^m+29^m$,

$$M_t(y)>1+\frac{1}{9C_m}\qquad\text{for every }t>0.$$

  The same $y$ works for all $t$. Every later value exceeds $y+y/(9C_m)$. Since $3^{41}<2^{65}$, every such prefix also satisfies $65s_t(y)>41t$. The witness may change with the bit length. The cutoff 485 is a sufficient width for the estimates, with no limit on the time to reach that width or to find a return.

**How the proof uses finite inputs.** Once a value fits in $5m$ bits, all higher input bits are zero. The [width bound](../lean/CollatzWidthGrowth.lean) then allows at most $C_m$ visits below $32^m$ on a nonrepeating orbit. Advancing each visit by $5m$ clocks gives distinct outputs from the same finite set. Summing the resulting bounds over successive size ranges controls the accumulated contribution of the odd-step $+1$. On any nonrepeating segment whose inputs stay above or at $32^{96}$, the actual growth factor is at most $9/8$ times the parity multiplier, for any segment length.

Consider a band $[W/2,W)$ with $32^{97}\le W\le32^m$ and $2x<W$. At its last upward crossing of $W/2$ the orbit lands at or below $3W/4$. If each visited point in the band admitted a positive time with $M_t\le1+1/(9C_m)$, concatenate $C_m$ such segments. Their combined multiplier stays at most $9/8$. Including the additive correction, each endpoint is at most $(3W/4)(9/8)^2<W$. This gives $C_m+1$ distinct visits below $32^m$, a contradiction. Intermediate values may leave the band.

**What remains open.** Lean proves that every positive orbit eventually repeats if and only if there are arbitrarily large $W$ for which some $m$ with $W\le32^m$ gives a successful relaxed test for **every** integer in $[W/2,W)$. Each integer may take its own time. Establishing those bands remains open. Any positive cycle passes the relaxed test over a full lap, so one must also prove that every positive cycle contains 1 to obtain the universal 7/13 conclusion.

**A check on the binary argument.** [CollatzTailControl.lean](../lean/CollatzTailControl.lean) proves the same affine lifting rule for the shortcut maps with odd branch $(3n+c)/2$ for odd $c$. With $c=5$, the finite seed $19$ follows $19\to31\to49\to76\to38\to19$. Its repeating parity block $11100$ never gives a positive prefix at or below $7/13$. The zero tail and the lifting rule alone therefore leave room for failure. This example concerns a different map.
