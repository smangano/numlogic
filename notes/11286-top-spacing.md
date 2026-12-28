# How often can the leading bits of 11286 repeat?

**Written argument.** If an orbit of 11286 escapes, it spends a vanishing fraction of time in **every** family of words made from a fixed list of repeated blocks in a fixed order. This holds uniformly over the position of the observation interval. In particular no such family can supply even an irregularly spaced positive-density subsequence of an escaping orbit. This bound leaves sufficiently sparse subsequences open. No escape or all-input cycling claim follows.

## A quantitative spacing rule

Let $F$ be one tick, $S$ the raw scan before dropping the first emission and $w(x)$ the bit length of a positive integer. The [three-state table](11286-boundary-cycles.md#why-a-boundary-gives-a-finite-search) reads from low to high. A **top** means the ordinary binary digits written from high to low, beginning with the highest one. Both words must actually have the number of bits being compared.

Suppose $x>0$, $y=F^p(x)$ with $p\ge1$, and the first $L\ge1$ bits of their tops agree. Write

$$
d=p+w(y)-w(x).
$$

The following bounds hold. The first is a convenient simple version.

$$
L<12^p,\qquad
L\le a_p\,2^{\lfloor p\log_2 3\rfloor}-1,
\qquad
a_0=1,\quad a_1=3,\quad a_2=8,\quad
a_n=2a_{n-1}+a_{n-2}+a_{n-3}\quad(n\ge3).
$$

Thus, for example, returning to a particular top of length 64 needs more than two ticks. These bounds include repeated visits to the same integer. In particular the width of a positive point of period $p$ is at most $a_p 2^p-1$ since its $d$ equals $p$.

### Align the wires

From the table, the state entering the highest one is A, B or C. The corresponding changes in width after a tick are $0,+1,-1$. State C here requires a one just below the top, read in B. That lower one emits zero. Hence a shrinking tick changes a leading `11` to a leading `10` if two output bits remain. If only one remains, the next tick cannot shrink either. There are no two consecutive shrinks. Positivity follows also from [injectivity](../lean/SmallMachinePermutation.lean) and $F(0)=0$.

Consequently $0\le d\le 2p$. If $d=0$ then $p=1$ and $L\le1$. Assume $d>0$ from now on.

At physical column $i\ge p$, layer $j$ of the $p$ scanners, numbered from $0$, reads bit $i-j$ of $F^j(x)$. Its emission goes directly into the next layer in this same physical column. The last emission is bit $i-p$ of $y$. This aligns all deletions without adding any wires at the low end. Let $b_i$ be bit $i$ of $x$, extended by zeros on the high side.

Start at column $i_0=w(x)+d-L=p+w(y)-L$. This is at least $p$ and at least $d$. Matching the tops, followed by the two zero tails, means that for **every** $i\ge i_0$ the last emission must be $b_{i-d}$.

Keep the states of the $p$ scanners entering this column and a queue of the $d$ bits $b_{i-d},\ldots,b_{i-1}$. The first item of the queue prescribes the last emission. In each state the map from input bit to emission is a permutation, hence their composition is a permutation. There is exactly one possible input $b_i$. Update the scanner states, drop the first item and append $b_i$. The next configuration is determined entirely by the present one.

The last one in the prescribed output occurs at column $i_0+L-1$. No two of the $L+1$ configurations at columns $i_0,\ldots,i_0+L$ can agree. A repeated configuration would make the output periodic from the earlier occurrence, containing a one followed eventually by zeros forever. This is impossible. Counting configurations gives $L+1\le3^p 2^d\le12^p$.

### Two reductions in the count

First, the stack cannot contain `CC`, `CBB` or `CBC`. In the preceding physical column a layer that now starts in C must have read a one in B, emitting zero. The next layer read that zero, so cannot now be in C. If it is now in B, it must previously have been in C and emitted zero. The third layer could not previously have been in C by the same no-`CC` rule. Reading zero from A or B takes it to A. At the starting edge of a layer its state is A, which also satisfies the rule. Counting words that avoid these three factors gives $a_p$ above. For length at least three, the allowed initial pieces are A, B, CA and CBA, after which the rest obeys precisely the same exclusions. These words need not all occur.

Second, the [raw scan identity](../lean/SmallMachinePermutation.lean#L136-L177) gives $S(z)\le 3z$ from state A, hence $2^p y\le 3^p x$. Write $P$ for the positive integer represented by the shared top. Using $y\ge P2^{w(y)-L}$ and $x<(P+1)2^{w(x)-L}$ gives

$$
2^d P<3^p(P+1).
$$

If $P\ge3^p$ this forces $2^d\le3^p$ by integrality. The count of configurations is then at most $a_p\,2^{\lfloor p\log_2 3\rfloor}$. Otherwise $2^{L-1}\le P<3^p$ already gives the claimed bound on $L$. Indeed $L\le 2^{L-1}$ and $a_p\ge3$.

### An exact small case

**Two successive positive rows never agree in their first five bits.** When $p=1$ and $d=0$, the first two bits already differ. When $d=2$, the inequality $4P<3(P+1)$ gives $P<3$, so $L\le 2$. When $d=1$, a queue of one bit and the scanner state have six possible combinations in principle. The pair (C, 0) cannot occur, because reaching C requires reading a one at the preceding physical column. Thus there are only five configurations and $L+1\le 5$. The example $59\to56$ attains four matching bits, with binary words `111011` and `111000`.

Waiting two ticks can increase the match. The orbit $1266\to1771\to2528$ starts with `10011110010` and ends with `100111100000`, sharing nine leading bits.

## Consequence for every fixed list of blocks

A bounded language here has the [usual meaning](1494-bounded-templates.md) of a subset of

$$
v_1^* v_2^* \cdots v_r^*
$$

with each $v_i$ a fixed nonempty finite word. Exponents may be zero, may vary independently and need not follow any recurrence. This permits fixed separating words as well. A finite union follows by summing the estimates. Reading the words in reverse merely reverses the list and each block.

Write $X_t=F^t(x)$. Assume $X_t$ escapes, meaning that it eventually stays above each finite bound. For every bounded language $B$ we have

$$
\lim_{T\to\infty}\ \sup_{s\ge0}
\frac{1}{T}\#\{t\in[s,s+T)\mid \operatorname{top}(X_t)\in B\}=0.
$$

Here $\operatorname{top}$ denotes the whole word. We prove this even with a fixed word $u$ before the list, by induction on the number of starred blocks. The base case is one finite word. It occurs finitely often, so its maximum fraction in any interval tends to zero.

For the induction step fix an arbitrary positive integer $m$. Split the words $uv_1^k v_2^*\cdots v_r^*$ into two groups.

* If $k\ge12^m$, all the words have a common top of at least $12^m$ bits. The spacing rule makes any two such visits more than $m$ ticks apart. There are at most $1+T/(m+1)$ visits in any interval of $T$ ticks.
* For $0\le k<12^m$ take the finite union over $k$ and apply the induction hypothesis with fixed prefix $uv_1^k$. Each maximum fraction tends to zero.

The upper limit is therefore at most $1/(m+1)$ for every $m$, which proves the assertion. No independence assumption enters the argument.

**Uniform finite version.** For every fixed bounded language and every $\varepsilon>0$ we can compute $C$ so that any interval of $T$ **pairwise distinct** rows of any orbit contains at most $\varepsilon T+C$ matches. Use $C=1$ for a fixed word. In the induction, choose $1/(m+1)\le\varepsilon/2$, allocate $\varepsilon/(2\cdot 12^m)$ to each of the $12^m$ shorter-prefix cases and add their constants plus one. This depends on the language and precision alone. The bound can be enormous. The same argument works for finite unions by splitting the allowance. On a nonperiodic orbit the whole two-sided sequence consists of distinct rows by bijectivity, so intervals may start at any integer time.

More generally, every countable set of possible limiting tops has zero weight in any limiting time distribution on an escaping orbit. To see this, append zeros on the low end for viewing finite words as infinite strings. For any fixed infinite string its prefix of length $12^m$ can occur with limiting fraction at most $1/(m+1)$ by spacing. The finitely many rows shorter than $12^m$ do not affect the limiting fraction. Each individual string thus has mass zero, and so does a countable union.

## What to stop searching for

For a nonzero seed, bounded popcount, bounded number of runs, and a fixed finite catalogue of templates with repeated blocks each give a bounded language. In an escaping orbit even the times satisfying any one **fixed** such bound have zero upper Banach density, the uniform statement above. For example the words of popcount at most $b$ lie in a product of at most $b$ copies of $1^*0^*$.

This rules out a growth proof that requires visits to a fixed block family at bounded time gaps. It leaves open schedules with increasingly long gaps, growing repertoires of blocks and descriptions that generate many distinct leading patterns. Conversely, a proof of positive upper Banach density of visits to one such family for a specified seed would imply that seed cycles, by the [permutation dichotomy](../lean/SmallMachinePermutation.lean#L103-L127).
