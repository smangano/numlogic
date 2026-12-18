# Why the unrestricted truncation bound would prove Collatz

Write $Z(m,u)=2\lfloor 3^m/2^{u+1}\rfloor+1$ and let $b_j$ count the odd inputs in the first $j$ shortcut steps from $Z(m,u)$. Section 2 of the [balanced-record note](../output/pdf/balanced-record.pdf) proposes an eventual bound on the maximum score over all cuts and admissible lengths. Consider just this fragment.

> For every fixed integer $A$ there is a threshold $M(A)$ such that for every $m\ge M(A)$ and $u\ge1$ with $Z(m,u)\le A$, if $2b_i>i$ for every $1\le i\le5m$, then $28b_{5m}-15(5m)\le2m+15$.

This statement is [equivalent to Collatz](../lean/CollatzPowerPrefixes.lean). Every positive integer occurs as a leading binary block of arbitrarily late powers of three. The integer proof finds two powers whose normalized leading digits are close enough that repeatedly multiplying by their normalized ratio cannot skip the desired interval. Appending one bit therefore produces any fixed odd $z\ge3$ as a cut infinitely often.

If $z$ were the least positive counterexample, it would be odd and all its iterates would be at least $z$. Each odd step at $x\ge3$ multiplies by at most $(10/3)/2$, so $2^j\le(10/3)^{b_j}$. Since $(10/3)^4<2^7$, every positive prefix satisfies $4j<7b_j$. Its score exceeds $j$, hence at $j=5m$ it beats $2m+15$ whenever $m>5$. Taking $A=z$ contradicts the fragment. Conversely, if every seed converges, the finitely many seeds up to $A$ reach the $1,2$ cycle in uniformly bounded time. Their scores then decrease by two every two steps. This reverse implication uses the fixed cap.

**How long can the gaps be?** Lean also proves that arbitrarily long consecutive runs of $P(m)\le5m$ would imply Collatz. Here $P$ is the note's maximum score. Even testing just the endpoint suffices. For a prescribed prefix $a$, choose $q=3^b/2^d$ with $1<q<(a+1)/a$ and fix $K$ with $q^K>4a$. For any starting exponent $N$, divide $3^N$ by a power of two to put it in $[1/4,1/2)$. Multiplying by $q$ repeatedly must enter $[a,a+1)$ within $K$ steps. The prefix therefore occurs between $N$ and $N+bK$. A least counterexample would force $P(m)>5m$ with bounded gaps, but the bound depends on that unknown seed. The observed run from 438 through 4095 cannot settle the question.

**A smaller sufficient test for Mersenne descent.** Suppose the orbit from $3^r-1$ stays above or at $2^r-1$ throughout the $5r$ window and the odd-count budget fails. At the last minimum of the parity balance we must have $Z\ge2^r-1$ and $3\nmid Z$. Let $u$ be the elapsed time, $d\ge1$ the deficit of odd steps relative to even steps, and $m=r+(u-d)/2$. Then $2^{r-1+u}\le3^m$. Using $3^{41}<2^{65}$ gives

$$17m+41(d-1)<41r.$$

Thus a candidate must retain at least $r>17m/41$ binary digits. A fixed seed can no longer recur at arbitrarily large $m$ under these constraints. [The conditional theorem](../lean/CollatzReachableCut.lean) keeps the exact remaining length $L=5r-u$ and threshold $2m+15d$. Proving the score bound on this smaller domain remains open.
