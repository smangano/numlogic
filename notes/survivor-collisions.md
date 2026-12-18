# Two surviving Collatz orbits can merge at tick 34

Let $T$ send an even integer to $x/2$ and an odd integer to $(3x+1)/2$. Say a seed **survives through tick** $i$ if $T^j x\ge x$ for $1\le j\le i$. Among the $n$-bit seeds above 1 that survive through $i$, can two have the same $T^i x$? The project tests $1\le i\le n$.

| Tick | Answer for every width $n\ge i$ | Evidence |
|---|---|---|
| $1\le i\le33$ | No | [Exact finite search](../paper/check-survivor-collisions.py) with the reduction below |
| $34\le i\le n$ | Yes, even requiring both seeds to survive through $n$ | [Lean theorem `survivor_not_injective`](../mathlib/SmallMachineRankCollisionPairs.lean) |

**Prior work.** The [Placego project record, G89](https://github.com/ghywel/placego/blob/main/PERIOD-TWO.md) and its [public discussion](https://rstation.ai/r/collatz/posts/35) report the same five pairs of parity classes at 34 ticks and 22 odd steps, with a multiplicative condition on every prefix. The discussion dates that result to October 6, 2026. We found the pairs independently and learned of G89 while checking the literature. Our computation below checks actual survival and uses a bound on the additive corrections. We make no priority claim. A [related online manuscript](https://rstation.ai/problems/collatz/papers/179) considers first meetings with a further restriction on which smaller starts can visit the two paths. The present test allows other visitors.

## One counterexample

Take $x=15\,231\,450\,875$ and $z=x+4$. The two seeds have 34 bits. Here is part of the calculation.

| Tick | From $x$ | From $z$ |
|---:|---:|---:|
| 0 | 15,231,450,875 | 15,231,450,879 |
| 1 | 22,847,176,313 | 22,847,176,319 |
| 2 | 34,270,764,470 | 34,270,764,479 |
| 3 | 17,135,382,235 | 51,406,146,719 |
| 32 | 37,096,058,018 | 111,288,174,056 |
| 33 | 18,548,029,009 | 55,644,087,028 |
| 34 | **27,822,043,514** | **27,822,043,514** |

Each trajectory stays strictly above its own start at all 34 positive ticks. The parity words, with 1 for an odd input and the earliest tick on the left, are

```text
1101101110011011010110110110110101
1111111101111011101101011000100100
```

The odd counts at tick 33 are 21 and 22. The lower orbit then takes the odd branch, while the upper orbit halves. Equal odd counts at tick 34 give the same multiplicative factor. The two accumulated additive corrections differ by exactly $4\cdot3^{22}$ after clearing the denominator $2^{34}$. That cancels the starting separation.

[Lean verifies](../mathlib/SmallMachineRankCollision.lean) that adding $t2^{34}$ to both starts preserves survival through 34 and gives common endpoint

$$
 27\,822\,043\,514+3^{22}t,\qquad t\ge0.
$$

The first 34 parities on each path stay fixed. After $j$ ticks with $a_j$ odd choices, the increase in that path is $3^{a_j}2^{34-j}t$. Its prefix satisfies $3^{a_j}\ge2^j$, so this increase is at least the increase in the seed.

## How the exact search rules out earlier collisions

Run `python3 -B paper/check-survivor-collisions.py`. This part uses exact integer arithmetic outside Lean. It is independent of the earlier [32-bit enumeration](scan-entropy.md#separate-check-on-merging-before-a-first-drop).

1. [The affine bound](../mathlib/SmallMachineRankSurvivorFibers.lean) gives $2^j x\le 3^{a_j}(x+j)$ on a surviving prefix. If $3^{a_j}<2^j$ and $j\le34$, then
   $x\le j3^{a_j}/(2^j-3^{a_j})\le686$. The last bound is a finite maximum. Check widths through ten directly. At all larger widths survival through 34 or fewer ticks is equivalent to the multiplicative prefix inequalities.
2. Two such seeds that collide at tick $i$ have the same odd count $k$ and gap $d\le i$ by `survivor_collision_gap`. Tick one is injective on odd seeds. At tick two or later both seeds must start with two odd ticks, so $4$ divides $d$.
3. For odd ticks at zero-based positions $p_1<\cdots<p_k$, write $2^iT^i x=3^k x+E$. Then
   $E=\sum_{j=1}^k3^{k-j}2^{p_j}$. The larger seed's correction is at least $3^k-2^k$, obtained by taking its odd steps first. The smaller seed therefore needs $E\ge(d+1)3^k-2^k$. The prefix immediately before its $j$th odd tick and the room left for later odd ticks give
   $p_j\le\min(\lfloor\log_2(3^{j-1})\rfloor,i-k+j-1)$. Discard a partial word if even these upper bounds cannot reach the required correction.
4. Each remaining $E$ determines $x$ modulo $2^i$ since $3^k$ is odd. Test the two words and the endpoint equation on those representatives, retaining the gap when the larger representative crosses the modulus.

Only 12, 79 and 525 candidates remain at ticks 32, 33 and 34 respectively. No candidates remain at smaller ticks after the small-width test and pruning. At 34 the five lower residues modulo $2^{34}$ are

```text
5348744187   7435082747   11843133435   15231450875   15257926651
```

All partners are four higher. The last three pairs have width 34. At each width $n\ge35$ these classes give exactly $5\cdot 2^{n-35}$ pairs surviving through tick 34. Requiring survival through the full width narrows the set further.

## How many pairs survive through the entire width?

Choose just the family with lower residue $15\,231\,450\,875$. Let $P_n$ count its pairs surviving through $n$. The two residue classes for the lower and upper members are disjoint.

For $n=35+m$, vary $t$ over $[2^m,2^{m+1})$. The common endpoint runs through every residue modulo $2^m$ exactly once because $3^{22}$ is odd. We can therefore prescribe any $m$-tick parity word after the meeting. Choose words with $k=\lceil (m+1)\log_3 2\rceil$ odd steps and $3^{a_j}\ge 2^j$ for each prefix. Rotation gives at least one such word per $m$ cyclic shifts. Even if the next tick halves the value, the total multiplier over these $m+1$ ticks is at least one. Both starts therefore survive through $n$.

[Lean proves the finite count](../mathlib/SmallMachineRankCollisionPairs.lean)

$$
 P_{35+m}\ge\frac1m\binom m{\lceil(m+1)\log_3 2\rceil}\qquad(m\ge2).
$$

Widths 34, 35 and 36 use $t=0,1,3$ respectively. This supplies a pair for every $n\ge34$. The two paths agree from tick 34 onward. For each fixed width we choose a suitable pair. This construction does not exhibit a single seed that survives forever.

[Lean also proves](../mathlib/SmallMachineRankCollisionRate.lean) that

$$
 \lim_{n\to\infty}\frac{\log_2 P_n}{n}=H_2(\log_3 2)=0.949955527\ldots
$$

The lower bound follows from the displayed binomial count. All lower members are numerical survivors, giving the matching upper bound. Equality of exponential rates permits $P_n$ to be a vanishing fraction of the survivor count.

## Why the scan bounds are unchanged

In the [adaptive scan proof](scan-entropy.md#what-if-the-scan-reads-the-whole-input-before-choosing-its-length), one target can account for at most $i+1$ surviving seeds at a fixed tick $i$. Allowing different ticks gives the convenient upper bound $(n+1)^2$. Even perfect injectivity at each tick would still leave up to $n$ choices of tick. The improvement in normalized logarithms would be at most $2\log_2(n+1)/n$, which tends to zero.

The [lower bound for scans chosen by width](scan-entropy.md#a-curve-for-the-required-scan-length) never used that counting step. Its limitation is the cost of guaranteeing survival if all unprescribed later ticks halve the value. A sharper estimate would need information about how often the **actual** continuation sustains survival. Counting how many seeds share one endpoint leaves that question unanswered.

For the Lean audit run `python3 -B experiments/SmallMachineRankAudit.py --mathlib /path/to/mathlib4` using the [build instructions](five-state-progress.md#reproduce).
