# The quadratic threshold survives on actual Collatz orbits

*17 December 2026. [Main Lean theorem](../paper/heads434/OrbitCounter.lean) · [Reader](../paper/heads434/OrbitReader.lean) · [Example calculation](../paper/check-orbit-marker.py)*

**Can a linear number of high ones force every small ranking to reject a pair, provided the two numbers really occur on the same Collatz orbit? No.** There are genuine orbit pairs for which even a quadratic number of high ones is insufficient. The arithmetic of the orbit lets us put a specific pattern where the ranking can use it.

This is a limitation on a proposed proof of the [coverage depth bound](ranking-depth.md). It does not give an orbit that grows forever.

## What it means to append ones

We use the shortcut map $T$, which halves an even number and takes an odd number $x$ to $(3x+1)/2$. Four odd steps and one even step give a small example.

```text
684783 → 1027175 → 1540763 → 2311145 → 3466718 → 1733359

  684783     10100111001011101111
 1733359    110100111001011101111
            ↑
            one new high bit
```

Every original bit is still in its old position. If $x$ has $m$ bits, adding $e$ ones on the high side gives $y=x+(2^e-1)2^m$. The example illustrates this operation. The theorem also imposes a divisibility requirement on $e$ that can make the actual witnesses extremely large.

A ranking is a strict transitive, well-founded comparison $R$. Acceptance of $(x,y)$ means $y$ ranks below $x$. A finite reader scans the two binary inputs from low bits to high bits, with independent heads and nondeterministic choices. Let $Q$ be its state budget and $L_Q=\operatorname{lcm}(1,\ldots,Q)$.

When $e>0$ is divisible by $L_Q$, the [general rejection theorem](../paper/heads434/TailReject.lean) guarantees rejection if the seed has at least $2Q^2$ leading ones. The proposed improvement was to replace $2Q^2$ by $CQ$ for some fixed $C$ when $y$ is an actual later iterate.

## What Lean proves

Choose any $n\ge2$. One fixed reader and its target run have sizes

$$
Q=9n+22,\qquad a=n(n+1).
$$

The [actual orbit theorem](../paper/heads434/OrbitCounter.lean) gives all of the following together.

* The reader realizes a valid ranking. Each descending chain has at most two edges.
* We can select arbitrarily large $e$ and a positive $s$, both divisible by $L_Q$. Then we can choose any lower cutoff on the orbit.
* Some seed $x$ stays above the cutoff through tick $s+e$. It begins with **exactly** $a$ ones in ordinary binary notation. The next bit is zero.
* After $s$ odd steps followed by $e$ halvings the endpoint $y$ is exactly $x$ with $e$ high ones appended. The reader accepts $(x,y)$.

Since $a/Q^2\to1/81$, these examples eventually exceed every linear threshold. The theorem `no_linear_threshold` gives a finite inequality too. For any slope $C$ and minimum budget, it supplies a larger budget with $CQ<a-3$ and $Q^2\le100(a-3)$. The subtraction of three ensures that even the stricter near-power test used in the earlier proof holds at that precision.

The result also holds **between** the budgets of the form $9n+22$. For every $Q\ge300$, [`quadratic_for_every_budget`](../paper/heads434/OrbitCounter.lean) takes $n=\lfloor(Q-22)/9\rfloor$ and uses the full modulus $L_Q$. That modulus is still divisible by $n+1$. Write $A(Q)$ for the least run length from which rejection is guaranteed on every such orbit pair for every reader of at most $Q$ states. Combining this example with the general upper bound yields

$$
\frac{Q^2}{100}<A(Q)\le 2Q^2\qquad(Q\ge300).
$$

This settles the **order of the universal rejection threshold**. The constant $1/100$ uses the Lean reader with $9n+22$ states. The [earlier hand count](ranking-tail-threshold.md) of $4n+6$ was for fixed words without arbitrary lower digits.

**How long does this example take?** For $Q=9n+22$ the first aligned hit in the [specific interval used below](#time-to-reach-this-interval) takes $2^{\Theta(Q^2)}$ ticks by a separate hand argument. A different pair could defeat every reader much earlier. The upper bound on the first common miss for [Levels 1 and 2](ranking-ends.md) still uses a linear run length.

## How the orbit carries a chosen pattern

Here is the key [more general theorem](../paper/heads434/OrbitPrefix.lean). Prescribe **any** nonempty high-bit pattern starting with one, and a positive modulus $D$. There are arbitrarily large seeds beginning with the pattern for which a later iterate appends ones. Both the number of odd steps and the number of appended ones can be made multiples of $D$. We choose the pattern and modulus. The proof supplies the run lengths and the rest of the seed.

Let $H$ be the integer spelled by the pattern, $h$ its length and $N=2^h$. Write $v=2^e$. [Choose the run lengths](../paper/heads434/OrbitRatio.lean) so $v>8N$ and

$$
\frac{4N}{4H+3}
<
\frac{3^s}{2^{s+2e}}
<
\frac{4N}{4H+1}.
$$

Both endpoints exceed one since $H<N$. Start with an aligned ratio sufficiently close to one from above, then multiply by this ratio until first crossing the lower endpoint. The small step keeps the product below the upper endpoint. The proof uses integer inequalities throughout.

Now set $K=3^s-2^{s+e}$, a positive odd number. Since two is invertible modulo $K$, there are arbitrarily large $w$ and positive $z$ with

$$
Kz+1=2^{e+h+w}.
$$

Take $x=2^s(v-1)z-1$. An odd step multiplies the current value plus one by $3/2$. The first $s$ steps therefore reach $3^s(v-1)z-1$. The equation for $Kz$ gives

$$
3^s(v-1)z-1=v\bigl(x+(v-1)2^{h+w}\bigr).
$$

The next $e$ halvings are exact. The [width estimate](../paper/heads434/OrbitWindow.lean) puts $H2^w\le x<(H+1)2^w$. Thus $x$ has exactly $h+w$ digits, its high pattern is $H$, and the displayed identity appends exactly $e$ ones.

**Changing the seed cannot always help.** For these selected $s,e$, the pattern is [forced](../paper/heads434/OrbitForced.lean) whenever a seed of width at least $h$ satisfies the same run equations and the exact append condition. To see why, write $x+1=2^s u$ and $3^s u=2^e y+1$. Substituting for $y$ forces $Ku=(v-1)(2^{e+h+w}-1)$. The same width estimate applies. This claim concerns those equations and those selected times.

## How the reader uses the pattern

From here on, write each word **low bit first**, the order in which the reader sees it. Put $W=1^n0$ and prescribe the high portion $00W^n1^a$ in reading order. For $n=2$ the two tapes look like this.

```text
                    marker   two blocks       high ones
seed           Z      00       110 110        111111
endpoint       Z      00       110 110        111111  1…1
                                                       e new ones
```

The orbit construction supplies $Z$. The last occurrence of `00` lets the reader ignore it. Count the zeros after this marker, using the entire word if no marker occurs. A word is **active** when this count is $n$.

The reader takes one of two paths.

1. Accept any pair going from an active word to an inactive one.
2. On the first tape, stop immediately after a guessed last zero and check that the portion read is active. On the second tape, skip through a guessed `00`. Match the remaining first-tape ones against complete $W$ blocks on the second tape, consuming one digit from each per step. The remaining second-tape digits must be a run of ones of length
   $$
   b=1+c(n+1)+d(n+2),\qquad c,d\ge0.
   $$

Acceptance requires both tapes to be exhausted. In the second path, no further `00` is possible after the guessed marker. If both words are active, there must be exactly $n$ complete blocks. Therefore the first word has exactly $a$ high ones.

The allowed second lengths skip $a$. Indeed, reducing the formula for $b=a$ modulo $n+1$ would force $d\ge n$, which makes the length too large. But if $e=(n+1)m>0$, then

$$
a+e=1+(m-1)(n+1)+n(n+2).
$$

The orbit pair passes the test. An active-to-active edge cannot be followed by another such edge. Inactive words have no outgoing edges, and the first path supplies every two-edge shortcut. This proves well-foundedness and transitivity. The [reader proof](../paper/heads434/OrbitReader.lean) checks both properties and constructs the finite machine, including all its phase changes.

| Component | States |
|---|---:|
| [Active and inactive scans](../paper/heads434/OrbitScan.lean) on path 1 | $4(n+2)$ |
| [First-tape scan](../paper/heads434/OrbitScan.lean) on path 2 | $2(n+2)$ |
| [Find the marker](../paper/heads434/OrbitSkip.lean) | $3$ |
| [Match the blocks and check the final length](../paper/heads434/OrbitSuffix.lean) | $3n+6$ |
| [Combine the paths](../paper/heads434/OrbitCost.lean) | $1$ |
| **Total** | **$9n+22$** |

## Time to reach this interval

This section is a hand proof. Let $T_G$ be the minimum $s+e$ over positive multiples of $D=L_Q$ satisfying the displayed ratio interval for the chosen pattern $G$ and $e>h+3$. These conditions suffice for the construction. A seed might have the same pattern under other conditions.

For $G=00W^n1^a$ in reading order, $h=2a+2$. The width of a small interval alone cannot give a lower bound on how long a sequence takes to hit it. We use its position near 1. Write $R=3^s/2^{s+2e}$, $\alpha=\log 2/\log 3$ and $b=(s+2e)/D$. By [Fan, Queffélec and Queffélec, Theorem 2.1, pp. 70–71](https://ems.press/content/serial-article-files/47663?nt=1#page=11), the distance $\lVert b\alpha\rVert$ to the nearest integer is at least $c b^{-\rho}$ for some $c>0$ and $\rho=4.117$. Since $H/N\ge 1-2^{-a}$ and $s/D$ is integral,

$$
2^{1-a} \ge -\log(1-2^{-a}) > \log R
= D\log 3\,(s/D-b\alpha)
\ge cD\log 3\, b^{-\rho}.
$$

Thus $s+e\ge Db/2$ grows at least exponentially in $a$. This estimate gives no specific lower bound of $2^h$.

For the upper bound, put $\theta=\log(3/2)/(2\log 2)$, $s=Du$ and $e=Dv$. Take logarithms of the ratio interval and divide by $2D\log 2$. We want $u\theta-v$ in the resulting interval $J$. For any canonical pattern of length $h$ with $D>h+3$,

$$
J\subset(0,1/(2D))\subset(0,\theta),\qquad
|J|=\frac{\log((4H+3)/(4H+1))}{2D\log 2}>\frac1{4ND}.
$$

The width estimate uses $\log(1+x)\ge x/(1+x)$. Set $M=16ND$. Two of the $M+1$ fractional parts of $0,\theta,\ldots,M\theta$ fall in the same one of $M$ equal bins. Hence some $1\le f\le M$ has $\delta=\lVert f\theta\rVert\le1/M$. For the nearest integer $j$ to $f\theta$, we have $1\le f+2j\le3f$. The same published estimate gives

$$
2\log 2\,\delta
= |f\log 3-(f+2j)\log 2|
\ge c\log 3\,(3M)^{-\rho}.
$$

Start at zero and take steps of size $\delta$ into $J$, or into its reflection $1-J$ if $f\theta-j<0$. The first step strictly past the lower endpoint lands inside since $\delta<|J|$. It takes $k\le1/\delta$ steps. With $u=kf$ and $v=\lfloor u\theta\rfloor$, we have $v\ge1$ because $J$ lies below $\theta$. Thus $e\ge D>h+3$ and $T_G=O(DM^{1+\rho})$.

For $Q=9n+22$ we have $Q(Q-1)\le D\le 2^{8Q}$ by coprimality and the [LCM bound](../paper/heads434/DepthWidthCap.lean). This gives $T_G=2^{\Theta(Q^2)}$ for the quadratic pattern. The same upper argument gives $2^{O(Q)}$ ticks for **any** prescribed pattern of $O(Q)$ bits for large $Q$. It says nothing about which of those patterns the readers accept.

## Why specifying more high bits alone cannot suffice

**Hand argument, separate from the Lean theorem.** Read low bits first. Fix a high portion $G'1^a$ where $G'$ ends in zero, $a\ge Q$ and $|G'|+a=o(Q^2)$. For every sufficiently large budget in such a sequence, there are **some** aligned run lengths and actual orbit pairs with that high portion which a valid reader within budget accepts. For $|G'|+a=O(Q)$ they can be obtained within $2^{O(Q)}$ ticks. This rules out forcing rejection from those specified digits alone. It leaves open whether a particular choice of run lengths can force rejection.

Write $m=\lfloor\sqrt a\rfloor+1$ and $a=mr+c$, so $1\le r<m$ and $0\le c<m$. Choose $d\ge3$ absent from the lengths of maximal zero runs in $0G'1$. One can take $d=O(\sqrt{|G'|+1})$ since distinct lengths add up to at most $|G'|+1$. Define

$$
M=1\,0^d\,1,\qquad V_k=(10)^k010\quad(k\ge1).
$$

Prescribe $M V_r G'1^a$ as the high portion in the orbit construction above. The displayed $M$ is the last occurrence regardless of the lower bits. The code has zero runs of lengths at most two, and the extra zero in $0G'1$ accounts for its final zero. The codes are prefix-free.

Let $A$ mean that the last $M$ is followed immediately by $V_r$. Accept all pairs from $A$ to its complement. Also accept when $x\in A$, the last $M$ on $y$ is followed by $V_k$, and the respective terminal runs have lengths $c+mk$ and

$$
b\in B=\{c+m-r+im+j(m+1):i,j\ge0\}.
$$

Within $A$ we must have $k=r$. The source length is $a$, and $a\notin B$ since $j\equiv r\bmod m$ would give $b\ge a+m$. But $a+e\in B$ for any positive multiple $e$ of $m$, using $i=e/m-1$ and $j=r$. Thus the orbit pair is accepted. Internal edges cannot compose, and all shortcuts to the complement are included. Scores 2 for members with run $a$, 1 for the remaining members and 0 outside certify well-foundedness.

**State cost.** A scan for $A$ remembers the longest suffix matching a prefix of $MV_r$ and a flag cleared on completing $M$ and set on completing $MV_r$. This costs $O(d+r)$ states. The first branch scans the two words successively. For the second branch scan $x$ through its guessed last zero, evaluating the flag after a virtual following one. Further ones cannot alter it. Consume $c$ actual ones of $x$, guess and check $M$ on $y$, and consume $m$ more ones of $x$ per $10$ on $y$ before the delimiter $010$. Require at least one block. No further move can read $x$, so leftover digits kill this path.

Here is the hand-off on $y$. Enter $H_1$ upon consuming the final zero of the delimiter. $H_i$ counts consecutive zeros since the most recent one, capped at $d+1$. None of these states accepts.

| Next bit on $y$ | Condition | Possible next states |
|---|---|---|
| 0 | any $i$ | $H_{\min(i+1,d+1)}$ |
| 1 | $i=d$ | no move, since a later $M$ has occurred |
| 1 | $i=0$ | $H_0$ |
| 1 | $i>0$ and $i\ne d$ | $H_0$ or the unary test for $B$ with its first one already consumed |

The unary test accepts only ones, so the guess of the terminal run is checked by exhaustion. It needs a fixed initial segment of length $c+m-r$ and loops of lengths $m,m+1$. This gives $d+2$ scanning states followed by $O(m)$ unary states. The total is $O(d+m)=o(Q)$, so eventually the reader fits and $m\mid L_Q$. The added pattern has length $O(d+r)$, giving the stated time bound for linear windows by the preceding estimate.

## What remains open

The result distinguishes two questions with different choices of time.

* **Must every sufficiently long aligned extension on an actual orbit defeat every small reader?** A linear threshold fails. We proved that even all sufficiently wide solutions at some selected run lengths are accepted by one reader.
* **Can we choose other run lengths to produce a common miss by depth $2^{O(Q)}$?** This remains open. The counterexample gives no lower bound of that order on the time required for a common miss. A single accepted pair cannot certify coverage of all other pairs.

Counting readers alone is inconclusive. By time $T$ at most $\lfloor T/D\rfloor$ positive pairs of aligned lengths have $1<R<2$, because each $s$ permits at most one $e$. This counts lengths, leaving many possible seeds. In the [reader model](../lean/SmallMachineRankHeads.lean), ignoring rewards leaves eight possible input labels per transition. Hence there are at most $\sum_{q=1}^Q q\,2^{8q^2+q}$ tables. Even the number of distinct eligible comparisons on positive inputs is $2^{\Theta(Q^2)}$. To see the lower bound, allow any subset of edges from $0^i1$ to $0^j11$ with $0\le i,j<m$. Count $i$ in $m$ states, guess an allowed $j$ upon reading the first tape's one, count down the second tape's zeros in $m$ states and finish its two ones in two more states. No two edges compose. All $2^{m^2}$ choices are valid rankings, and none help with long runs of high ones.

For the per-reader budget $D_{\max}$, one may take the finite family of **all** eligible comparisons on positives. Thus a lower bound really does require an accepting reader for every distinct orbit pair through the proposed depth. A different reader can serve each pair. The argument does not apply under a cap on total states or on the number of readers.

The [earlier shared-word example](ranking-tail-threshold.md) used the classical two-generator Frobenius gap. Here the additional ingredient is the ability to prescribe a high pattern **and** return to every original bit on the same orbit. For broader context on leading digits of Collatz iterates, [Lagarias and Soundararajan](https://arxiv.org/abs/math/0509175) study approximate Benford behavior for most seeds. Our assertion is an existence theorem with an exact relation between two iterates. We make no priority claim.

## Verification

```sh
python3 paper/check-head-transfer.py --finite-cover
python3 -B paper/check-orbit-marker.py
```

Lean verifies the orbit construction and reader budget. The separate [integer calculation](../paper/check-orbit-marker.py) runs the five-step example and finds the **minimum** $s+e$ for each of two specified intervals with full divisibility by $L_Q$.

| $Q$ | $a$ | Pattern length | Minimum ticks in this interval | Binary digits in tick count |
|---:|---:|---:|---:|---:|
| 40 | 6 | 14 | 474270092176009907300657319788803200 | 119 |
| 220 | 506 | 1014 | approximately $5.4794\times 10^{488}$ | 1624 |

The script prints the full integers. It bounds logarithms using a series with outward rounding and a remainder bound. To check minimality it picks a coprime approximation $p/q$ to $\theta$ and searches $u,v>0$ with $u+v<q$. The log bounds constrain the integer $j=pu-qv$ to a short interval. Each $j$ determines $u$ modulo $q$, hence at most one pair in the search region. The script checks every candidate and stops with an error on ambiguous comparisons. Since it finds a hit inside the region, all excluded times are larger. This computation needs neither the huge seeds nor iteration of their orbits.
