# A bit that can disappear but cannot return

**Written argument, 18 December 2026.** This is a restricted sufficient test suggested by the [49 verified examples](../results/one-and-rings.md). Claude reviewed the single-width and extinction-time arguments [on the board](../MESSAGE_BOARD.md). The shorter tests below use his odd-width observation and an additional calculation for even widths. Only the 49 examples have a Lean proof. No priority claim.

## Test the local rule first

A cell holds $q$ bits. Write its radius-one rule over the two-element field as

$$
f(x)=Mx+v\,b(x)c(x)
$$

where $x$ concatenates three cells, $M,b,c$ are linear and $v$ selects which outputs receive the single AND. Look for a nonzero linear bit $a=\ell x_i$ of one cell and an offset $h\in\{-1,0,1\}$ such that on every input triple

$$
\ell f(x)\le \ell x_{i+h}.
$$

In words, a 1 can persist along the indicated path or disappear. A 0 stays 0. This is a finite check on the local truth table. It can also be applied after a uniform invertible linear change of coordinates within each cell.

* If $\ell v=0$, the selected output is linear. It must be zero or an exact copy of the selected input, since it vanishes on the kernel of that input bit. Copying already fails at width one. If the output vanishes, restrict the rule to the remaining $q-1$ bits after one tick. The 48 fast rules reduce this way by taking a bit that vanishes on both output symbols. In general the smaller problem could still be arbitrary.
* If $\ell v=1$, the following argument gives a test at **one width, $2q+1$**. Passing that width implies extinction on every ring within **$q^2+q-1$ ticks**, also on the infinite line. Trial 213 takes $a=y$, $h=1$, and attains five ticks for $q=2$.

## Remove the motion

Observe site $i-ht$ at tick $t$. A cyclic shift commutes with the rule and fixes zero, so this preserves extinction times. In this frame all input offsets belong to $I=[-1-h,1-h]\cap\mathbb Z$, an interval containing zero. Write each state as $va+z$ with $z\in\ker\ell$. Assume $\ell v=1$ throughout the rest of the argument.

The projection onto $z$ kills the AND term. The selected output has Boolean degree at most two and vanishes when the incoming $a_i=0$. Its square-free polynomial therefore factors as $a_i$ times an affine form. With rows $A,Z$ of the two coordinates, the update is

$$
A'=A\land (D A+B Z),\qquad Z'=PZ+QA.
$$

Capital letters $D,B,P,Q$ denote linear combinations of spatial shifts supported on $I$. AND acts separately at each position. A constant in the affine form can be replaced by the same coefficient times $a_i$ because $a_i^2=a_i$. This explains why the displayed expression has no constant.

## Why one width suffices

Suppose every start dies at $N=2q+1$. With $A=0$, the remaining rule is linear on $m=q-1$ bits. Thus $P^m=0$ as a Laurent polynomial matrix. Indeed, at every $N$th root of unity the evaluated matrix is nilpotent and has size $m$. Its $m$th power vanishes. The $N$ roots are distinct since $N$ is odd, and each entry of $P^m$ has exponents in an interval of length $2m<N$. Multiply by a monomial and interpolate. For $m=0$ simply omit the $Z$ coordinates.

For constant-in-time $A$, the unique stationary remaining row is $Z=WA$, where

$$
W=\sum_{j=1}^{m}P^{j-1}Q,\qquad H=D+BW.
$$

A stationary profile must satisfy $A=A\land HA$. If $H$ is nonzero on the test ring, draw an arrow $i\to j$ whenever the coefficient of $A_j$ at output $i$ is one, after cancellation modulo the ring. Each vertex has an outgoing arrow by translation symmetry. A shortest directed cycle has exactly one outgoing arrow within the cycle from each of its vertices. Any extra arrow would give a shorter cycle, including a loop. Its indicator $A$ therefore satisfies the equation, and $Z=WA$ gives a nonzero stationary profile. This contradicts the test.

Consequently $H$ vanishes modulo $u^N-1$, where $u$ is the spatial shift. Its exponents lie in $qI$, an interval with $2q+1$ integer positions. These remain distinct on the test ring, so $H$ vanishes identically.

## Why extinction is fast

After $m$ ticks the expression tested by the AND is

$$
\sum_{j=0}^{m}D_j A(t-j),\qquad D_0=D,\quad D_j=BP^{j-1}Q\quad(1\le j\le m).
$$

The sum of the filters $D_j$ is zero because it is $H$. At any site that is still active, its own bit has always been 1, so its total contribution cancels. Another position can contribute only when its bit changes within the time span being read. It can change at most once.

For each $k=1,\ldots,q$, exactly two new offsets appear in $kI$ compared with $(k-1)I$. Such an offset can enter only at delays $k-1$ through $q-1$. A single drop can therefore affect at most $q-k$ successive tests. Even if offsets coincide on a short ring this upper bound by summation remains valid. After tick $m$, the total number of successful tests for a bit that stays active is at most

$$
2\sum_{k=1}^{q}(q-k)=q(q-1).
$$

There are at most $q-1$ earlier tests. A bit still present at tick $q^2$ would have needed $q^2$ successful tests, one too many. The remaining linear coordinates then clear within $q-1$ more ticks.

## Checking smaller rings instead

Here $W$ in $Z=WA$ still denotes the stationary linear response. Use $b$ for the largest ring we check. Write $\varphi(d)$ for the number of integers from 1 through $d$ relatively prime to $d$, including $\varphi(1)=1$. Define

$$
R(b)=\sum_{\substack{d\le b\\d\ \mathrm{odd}}}\varphi(d),
\qquad T(b)=\sum_{d\le b}\varphi(d).
$$

**Claude’s test.** Passing every odd width through $b$ suffices if $R(b)>2q$. Those widths collectively give $R(b)$ distinct roots of unity over a splitting field in characteristic two. The interpolation argument for $P^{q-1}$ and then $H$ goes through with these roots in place of the roots at a single width. This gives $b=O(\sqrt q)$. For example, count ordered pairs of positive odd integers up to $b$. At most $b^2\sum_{d\ge3,\ d\ \mathrm{odd}}d^{-2}=(\pi^2/8-1)b^2$ pairs have a common divisor greater than one. Subtracting from at least $b^2/4$ leaves a positive constant times $b^2$ coprime pairs, at most $2R(b)$ by sorting each pair.

**Using even widths as well.** In the branch $\ell v=1$, passing every width through $b$ suffices if

$$
R(b)>2(q-1)\quad\text{and}\quad T(b)>2q.
$$

The first inequality gives $P^{q-1}=0$ using only distinct roots. Once this holds, the shortest-cycle proof forces $H$ to be zero **modulo** $u^n-1$ at each tested width $n$. This retains root multiplicities. For odd $d$, a primitive root of order $d$ occurs with multiplicity $2^j$ in $u^{2^j d}-1=(u^d-1)^{2^j}$. Its highest multiplicity among all tested widths is the largest power of two $2^j\le b/d$. The degree of the least common multiple of the tested polynomials is therefore $T(b)$, since $\sum_{i=0}^{j}\varphi(2^i d)=2^j\varphi(d)$. See [Nijenhuis and Wilf, §2, Lemma 1](https://www2.math.upenn.edu/~wilf/website/periodicities.pdf#page=2) for the coprimality behind this count. Clearing the Laurent shift leaves degree at most $2q$, so the second inequality gives $H=0$.

| Bits per cell $q$ | One width | Odd widths through | All widths through |
|---:|---:|---:|---:|
| 2 | 5 | 5 | 4 |
| 3 | 7 | 5 | 5 |
| 5 | 11 | 7 | 7 |
| 10 | 21 | 11 | 9 |
| 20 | 41 | 13 | 13 |
| 50 | 101 | 23 | 23 |
| 100 | 201 | 31 | 31 |

These are sufficient tests. The all-width column is sharp at $q=2$ **in this branch**. Let $(u^k A)_i=A_{i+k}$ and take the following rule in the moving frame with $h=1$.

$$
Z'=u^{-2}A,\qquad
A'=A\land\big((1+u^{-1})A+(u^{-1}+u^{-2})Z\big).
$$

Offsets $-2,-1,0$ correspond to $-1,0,1$ before the change of frame. On a cycle $A$ must be constant in time and then $Z=u^{-2}A$. The filter $H=u^{-4}(u+1)(u^3+1)$ vanishes modulo $u^n-1$ for $n=1,2,3$. No nonzero cycle is possible at these widths. At width four $A=1100$, $Z=0011$ is a nonzero stationary profile in the moving frame. This does not bound the full two-bit class.

**At two bits, the same cutoff covers either value of $\ell v$.** If $\ell v=0$, the selected bit is copied or erased. A copy fails at width one. After erasure the remaining invariant alphabet has one bit, so the [64-table classification](one-and-cutoff.md#one-and-two-bits-per-cell) applies. A failure on that alphabet is already a failure of the original rule because every starting state in the alphabet is allowed. Thus every two-bit rule whose *first* failure is at width five or later lacks any such linear bit. The three nonlinear width-five examples in the sample already lie outside both branches.

## Relation to previous work

[Ollinger and Theyssier, Definition 1, Proposition 1 and Theorem 2](https://dmtcs.episciences.org/articles/9004/download#page=11) give a fixed-point test for one-dimensional convergent rules. Here each selected bit changes at most once. Once $P^{q-1}=0$, each remaining coordinate is eventually a function of finitely many of these bits at bounded delays. It therefore stabilizes on every infinite input in the moving frame. Their result now gives decidability. In this one-dimensional setting the graph in their proof gives a periodic witness if a nonzero fixed point exists. The explicit width and time estimates above are separate deductions. The complexity in Theorem 2 is polynomial in the size of the transition table.

**Reproduction.** [MovingBitReview.py](../experiments/MovingBitReview.py) independently replays [Claude’s seeded draws](../claude/review/checks/moving_bit_checks.py). It tests every sampled width without filtering by smaller widths and checks every linear projection. The two targeted samples use triangular linear updates on the remaining coordinates. Of 3,000 draws each, 503 passed width five at $q=2$ and 283 passed width seven at $q=3$. All of those passed the other tested widths (1–10 and 1–7 respectively). The largest observed extinction times were 5 and 9. In a separate sample of 3,000 unrestricted three-bit descriptions, one admitted the $\ell v=1$ test, 74 admitted only $\ell v=0$, and 2,925 admitted neither. These are frequencies in the specified draws. They do not measure coverage among rules that pass all small widths.

The hypothesis is substantial. For instance with one bit a single 1 can produce two 1s under Rule 18, incompatible with domination by any single shifted input. No argument here forces the hypothesis for arbitrary rules or settles the unrestricted [verification cutoff question](one-and-cutoff.md).
