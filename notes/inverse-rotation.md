# Fast Collatz predecessors in every sufficiently long subinterval

**Written argument for review.** Let $X=2^n$ and let $\tau(x)$ count ordinary Collatz steps until the first visit to 1, with value $\infty$ if that never happens. Call $x$ fast when $\tau(x)\le A\ln x$, where $A=523/50=10.46$. An ordinary step on an odd input takes $x$ to $3x+1$. A shortcut combines that step with the following halving.

**Claim.** There are constants $c,C>0$ such that for all sufficiently large $n$, every interval of consecutive integers $[L,U)\subseteq [X,2X)$ with integer endpoints and length

$$
 U-L\ge C X n^{-1/(2\rho)},\qquad \rho=4.117,
$$

contains at least $c(U-L)$ fast seeds. In particular the simpler length threshold $X/n^{0.12}$ suffices for all sufficiently large $n$. Along an infinite sequence of $n$, the claim holds down to $C' X/\sqrt n$ for another constant $C'$. All the intervals at a given width use the same constants and the same first-hit deadline.

Thus one can prescribe the leading 1 and a further $\lfloor 0.12\log_2 n\rfloor$ high bits arbitrarily and still find a uniform positive fraction of fast seeds among the completions. With slack in the deadline one can [also prescribe low bits](inverse-blocks.md#4-fixing-high-and-low-bits-together).

## 1. Two inputs to the proof

* [Mazur's positive-density bound](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/) gives some $0<d\le1$ such that at least $dX$ positive integers below $X$ are fast, for all large $X$. At least $dX/2$ of them are at least $dX/2$. Double each of these until it first belongs to $[X,2X)$. Each doubling adds one step and increases the deadline by $A\ln 2>1$. A given image has at most $J=\lceil\log_2(2/d)\rceil+1$ preimages by this procedure. Thus at least $\gamma X$ seeds in $[X,2X)$ are fast, where $\gamma=d/(2J)$.
* The [synchronization estimate](https://arxiv.org/html/2611.39424v1#S13.SS7) gives $K\ge1$ such that for each fixed displacement $d'\in\{1,-1,-2,-3,-4,-5\}$, at most $K2^n/\sqrt n$ residues modulo $2^n$ fail to merge with their translate by $d'$ after $n$ shortcuts with equal numbers of odd steps. Here $K$ can be taken to be the maximum for these six displacements. The test depends only on the initial residue. Both paths have spent the same number of ordinary steps when they meet.

The project has separate Lean rebuilds of [the first input](../paper/mazur-audit/README.md) and [the second input](../paper/synchronization-audit/README.md). The deduction here is on paper.

## 2. Transporting a deadline by a rotation

On the circle $[0,1)$ with Lebesgue probability measure $\mu$, put

$$
 x(\theta)=\lfloor X2^\theta\rfloor,\qquad
 \alpha=\log_2 3,\qquad R\theta=\{\theta+\alpha\}.
$$

Each integer $x$ in our interval occupies angular length $\log_2((x+1)/x)$ between $1/(2X\ln 2)$ and $1/(X\ln 2)$. Hence the set $G$ of fast angles has measure at least $g=\gamma/(2\ln 2)$.

Write $x=x(\theta)$, $y=x(R\theta)$ and $b=\lfloor\theta+\alpha\rfloor\in\{1,2\}$. Multiplication by three followed by normalization into the same dyadic interval gives

$$
 d'=3x+2-2^b y=2-3\{X2^\theta\}+2^b\{X2^{R\theta}\}\in\{0,1,2,3,4,5\}.
$$

The right-hand side is integral, greater than $-1$ and less than 6. Compare two pairs of integers:

$$
 (2x,2x+1)\qquad\text{and}\qquad(3x+2,2^b y).
$$

Outside a set $E$ of angles of measure at most $D/\sqrt n$ with $D=7K/\ln 2$, both pairs merge with equal odd counts at shortcut $n$. Indeed, $2x$ visits each residue at most twice as $x$ runs through $[X,2X)$, and $3x+2$ visits each residue exactly once. In the second comparison take the union of the five possible nonzero shift exceptions. This handles the fact that the displacement can depend on the input.

Every start in these comparisons is at least $2X$, so none can reach 1 during the first $n$ shortcuts. Thus each pair has equal ordinary first-hitting times, including the possibility of two infinite times. If $\tau(x)$ is finite, the two equalities give

$$
 1+\tau(x)=\tau(2x)=\tau(2x+1)=2+\tau(3x+2)
          =2+b+\tau(y).
$$

**A good rotation saves at least two ordinary steps.** Specifically, $\tau(y)=\tau(x)-(1+b)$. [Lean checks the transfer of a visit to 1](../lean/CollatzInverseClock.lean) given the two balanced meetings. The rotation compares related starts. It does not trace the trajectory of one integer.

Choose $\delta=g/(4D)$ and $Q=\lfloor\delta\sqrt n\rfloor$. Keep the angles

$$
 G_* = G\setminus\bigcup_{j=0}^{Q+2}R^{-j}E.
$$

For large $n$, $\mu(G_*)\ge g-(Q+3)D/\sqrt n\ge g/2$. For every $\theta\in G_*$ and $4\le j\le Q+3$ the angle $R^j\theta$ is fast. Indeed $2j\ge8>A\ln2$, covering the largest possible reduction in the deadline between two seeds in the same dyadic interval. No independence between the failures has been assumed.

## 3. From a positive mass to every arc

Choose coprime $p,q$ with $1\le q\le Q$ and $|q\alpha-p|\le 1/Q$. This follows by placing the $Q+1$ fractional parts of $k\alpha$ for $0\le k\le Q$ in $Q$ equal bins, subtracting two from one bin, and reducing the fraction. The denominator tends to infinity since $\alpha$ is irrational.

For any $\theta$, the $q$ points $R^j\theta$ for $4\le j\le q+3$ differ in circular distance by at most $1/Q\le1/q$ from the points of a translated regular grid. Compare $R^{4+k}\theta$ to $R^4\theta+kp/q$ for $0\le k<q$. Inside an arc $I$ of length $\ell\ge6/q$, trimming $1/q$ from either end leaves at least $q\ell-3\ge q\ell/2$ grid points. Consequently

$$
 q\,\mu(G\cap I)\ \ge
 \sum_{j=4}^{q+3}\mu(R^j G_*\cap I)
 = \int_{G_*} \sum_{j=4}^{q+3}\mathbf1_I(R^j\theta)\,d\mu(\theta)
 \ \ge\ \tfrac14 gq\ell.
$$

Each summand uses $R^jG_*\subseteq G$. The factor $q$ allows for all overlaps.

For $[L,U)$, its angular length $\ell=\log_2(U/L)$ is at least $(U-L)/(2X\ln2)$. Thus $U-L\ge12(\ln2)X/q$ suffices. Each fast integer occupies length at most $1/(X\ln2)$, giving at least $g(U-L)/8$ fast integers. Take $c=g/8$.

## 4. How large a denominator can be guaranteed?

[Fan, Queffélec and Queffélec, Theorem 2.1, pp. 70–71](https://ems.press/content/serial-article-files/47663#page=11) give $\|p/\alpha\|\ge c_0p^{-\rho}$ with $\rho=4.117$, where the norm is distance to the nearest integer. For large $Q$ the chosen numerator satisfies $1\le p\le 2q$, whence

$$
 1/Q\ge|q\alpha-p|\ge\alpha\|p/\alpha\|
 \ge\alpha c_0(2q)^{-\rho}.
$$

As $Q\ge\delta\sqrt n/2$ for large $n$, this proves the stated uniform scale. Without this Diophantine estimate the arc result still applies at the selected denominators. In particular there are arbitrarily large coprime approximants with $|q\alpha-p|\le1/q$ by the same pigeonhole argument. For each such $q$, set $n=\lceil(q/\delta)^2\rceil$. Then $q\le Q$ and $q\asymp\sqrt n$. The grid argument only needs an error of at most $1/q$ in each point, which holds for these approximants as well.

## 5. What remains uncontrolled

The closed form of Mazur's final counting step uses a dyadic choice of terminal scale in $[X,2X)$ and bounds the resulting sources in $[X,32X)$. See the [pinned source archive](https://www.proofatlas.ai/papers/positive-density-log-time-collatz/positive-density-log-time-collatz-v2.1-source.zip) under `Erdos1135/ND/PositiveDensity/`, especially `Geom2ShiftedWideSymmetricRootSideCommonFloorFullTerminalPhysical.lean` (`fullTerminalShift_spec` and `fullTerminal_source_mem_target_and_window`) and `Geom2ShiftedWideSymmetricExplicitCutoffCount.lean`. In `Geom2ShiftedWideSymmetricTerminalWeightedCensus.lean` the weighted comparison at lines 114–161 accepts a nonnegative function of the source. Choosing a short-interval indicator there would require a lower bound on the successful weight *inside* that interval. The overall lower bound gives no such estimate by itself.

The use of irrationality for invariant sets is related to [Petojević and Tamura, Lemma 7.2](https://arxiv.org/html/2611.39424v1#S7), which uses the group generated by $\ln 2$ and $\ln 3$. Here the finite deadline varies with the source and the proof controls its change at each rotation. We make no priority claim.

The rotation argument spends $O(n^{-1/2})$ exceptional mass per move. With a fixed positive mass to start from, this estimate only pays for $O(\sqrt n)$ moves. Even a perfectly chosen uninterrupted chain from a fast seed has at most $A\ln(2X)/2=O(n)$ links, since each link lowers the remaining hitting time by at least two. Intervals with only $2^{\lfloor\sqrt n\rfloor}$ integers would require about $2^{n-\lfloor\sqrt n\rfloor}$ grid points for the covering argument in Section 3. This leaves the short-block question open.
