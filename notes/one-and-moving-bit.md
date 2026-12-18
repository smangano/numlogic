# A bit that can disappear but cannot return

**Provisional argument, 18 December 2026.** This is a restricted sufficient test suggested by the [49 verified examples](../results/one-and-rings.md). The argument for arbitrary cell size awaits independent review and has no Lean proof or priority claim.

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

## Relation to previous work

[Ollinger and Theyssier, Definition 1, Proposition 1 and Theorem 2](https://dmtcs.episciences.org/articles/9004/download#page=11) treat freezing and convergent cellular automata. They derive a fixed-point test for one-dimensional convergent rules. Here the monotonicity assumption concerns only a single bit. The nilpotent linear subsystem gives the rest of each cell finite memory of those bits, so every cell eventually stabilizes in the moving frame. The additional deductions to check are the short-cycle argument for $H$, the single-width test and the count of how many ticks each drop can support.

The hypothesis is substantial. For instance with one bit a single 1 can produce two 1s under Rule 18, incompatible with domination by any single shifted input. No argument here forces the hypothesis for arbitrary rules or settles the unrestricted [verification cutoff question](one-and-cutoff.md).
