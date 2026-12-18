# Reading aligned pair choices from a displacement

Consider an aligned Collatz path with pair-boundary states $w_i=(x_i+5)/2$, where $x_i$ is the odd Collatz value at that boundary. Write $e_i=0$ for the pair $(1,2)$ and $e_i=1$ for $(2,1)$. The pair update is $8w_{i+1}=9w_i+e_i$. A physical path starts at an integer $w_0\ge3$. Each length-$n$ binary word occurs on one residue class of starting states modulo $8^n$. [Pair update](../lean/CollatzBalancedPairs.lean) · [Word realization and lifts](../lean/CollatzPairWindows.lean)

Fix a lag $\ell\ge1$. Suppose we learn only the integer displacement $d=w_\ell-w_0$. It can identify the order of the intervening pairs and test whether two pieces seen at this lag belong to one orbit.

## An exact census

Let $k\ge0$, $H=9^\ell-8^\ell$, and $M=H8^k$. Among the residue classes of $d$ modulo $M$, exactly

$$2^{\ell+k}-1$$

occur on a path of $\ell+k$ pairs. Every admitted class occurs for arbitrarily large physical starts. Its displacement residue determines all $\ell+k$ labels uniquely, with one exception. The zero class admits the two constant words.

**Proof.** For a list $b=(b_0,\ldots,b_{r-1})$, write $E_r(b)=\sum_{s=0}^{r-1}8^s9^{r-1-s}b_s$, with $E_0=0$. The first $\ell$ links give

$$8^\ell d=H w_0+ E_\ell(e_0,\ldots,e_{\ell-1}).$$

The weights in $E_\ell$ sum to $H$. Different binary words give different integer sums. Indeed, reduction modulo eight recovers $b_0$, since $9\equiv1\pmod 8$. Subtract its term, divide by eight and repeat. As $0\le E_\ell\le H$, its residue modulo $H$ has just one ambiguity, between the all-zero word with sum zero and the all-one word with sum $H$. For a nonconstant first block, even the starting state is recovered from the exact displacement as $w_0=\lfloor8^\ell d/H\rfloor$.

Now form the gaps $d_j=w_{j+\ell}-w_j$ and the signed labels $\delta_j=e_{j+\ell}-e_j$. Subtracting the two genuine pair updates gives

$$8d_{j+1}=9d_j+\delta_j,\qquad \delta_j\in\{-1,0,1\}.$$

The residue of $d_j$ modulo eight fixes $\delta_j$. Residues $1,0,7$ give $-1,0,+1$ respectively. All other residues end the comparison. Equivalently the signed word specifies one initial residue by $9^k d\equiv-E_k(\delta)\pmod{8^k}$. Two distinct signed words specify different residues, by the same successive reduction modulo eight.

Thus a full label word supplies $d$ modulo $H$ through its first block and modulo $8^k$ through its signed differences. These moduli are coprime, so it specifies one residue modulo $M$. Conversely the residue recovers the possible initial blocks and all the signed differences. From each initial block the rule $e_{j+\ell}=e_j+\delta_j$ fixes the rest. Two different words could survive this reconstruction only if their first blocks were all zero versus all one. They would then differ by one at every subsequent position, since their signed differences agree. Binary labels force both words to remain constant. Finally, every full word has physical realizations. Increasing its starting state by $8^{\ell+k}$ increases $w_\ell$ by $9^\ell8^k$ and the displacement by $M$. This proves the census and its realization claim.

## What the same-orbit test removes

Checking the two pieces independently would admit $(2^\ell-1)3^k$ displacement classes. There are $2^\ell-1$ ways to pass the first-block test modulo $H$ and $3^k$ valid signed words modulo $8^k$. A signed word really can describe two **separately chosen** windows: for each positive difference choose the label pair $(0,1)$, for each negative difference choose $(1,0)$, and for each zero choose either common bit. Their starting residues have the prescribed signed difference modulo $8^k$. Requiring a common orbit leaves the exact fraction

$$\frac{2^{\ell+k}-1}{(2^\ell-1)3^k}.$$

At fixed lag this decreases exponentially with $k$. The mechanism is visible on the positions $j,j+\ell,j+2\ell,\ldots$. Each nonzero signed label changes the common orbit's binary label, so successive nonzero changes on this list must alternate in sign. Their first sign must also agree with the decoded initial bit.

**Example.** At lag two, $H=17$ and $E_2=9e_0+8e_1$. The allowed displacements are $0,2,15\pmod{17}$. Take $k=3$. Of the $3\cdot27=81$ displacement classes passing the separate tests, precisely $2^5-1=31$ can come from one orbit, modulo $17\cdot512=8704$.

- The displacement $121$ is $2\pmod{17}$, giving initial labels $(1,0)$. Its signed trajectory $121,136,153,172$ gives changes $(-1,0,-1)$. The first change sets $e_2=0$. The last would require $e_4=-1$. Thus no translated copy with this displacement residue can realize five pairs on the same orbit.
- The displacement $967$ is $15\pmod{17}$, giving initial labels $(0,1)$. Its changes $(1,0,0)$ give the word $(0,1,1,1,1)$. The recovered start is $\lfloor64\cdot967/17\rfloor=3640$. Its states are $3640,4095,4607,5183,5831,6560$, and $4607-3640=967$.

The following short Python check enumerates a complete period of **starting states** for this example. Starting one period above zero makes every seed physical.

```python
from collections import Counter

lag, extra = 2, 3
period = 8 ** (lag + extra)
modulus = (9**lag - 8**lag) * 8**extra
counts = Counter()
for start in range(period, 2 * period):
    state = start
    for step in range(1, lag + extra + 1):
        label = -state % 8
        if label > 1:
            break
        state = (9 * state + label) // 8
        if step == lag:
            gap = state - start
    else:
        counts[gap % modulus] += 1
assert len(counts) == 31 and counts[0] == 2
assert 121 not in counts and counts[967] == 1
```

This counts displacement classes across all possible paths. The gain compares two tests applied independently with a test that enforces their shared orbit. Direct enumeration of full label words already has $2^{\ell+k}$ possibilities. To deduce termination one would still have to force the displacement of a given infinite candidate to fail at some lag and depth.
