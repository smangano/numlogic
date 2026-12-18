# How early can a whole Collatz block merge?

**Written proof for review, 17 December 2026.** The deterministic parts have [Lean checks](#8-scope-and-reproduction). The probability estimates below have not been formalized. The [application to the inverse tree](one-hit-blocks.md) is separate.

## 1. Claim and motivation

Use the shortcut $T(x)=x/2$ for even inputs and $(3x+1)/2$ for odd inputs. Write $q_j(x)$ for the number of odd inputs through $j$ shortcuts. Call this the clock. Agreement means the same endpoint and the same clock. It persists forever.

Take $2^k$ consecutive starts $A+i$, $0\le i<2^k$. Fix **any** residue $A\bmod 2^k$ in advance, including zero for aligned blocks. Choose the remaining infinite sequence of bits independently and fairly. We work on that probability space throughout. Equivalently, for a deadline $t\ge k$, count the $2^{t-k}$ extensions modulo $2^t$. Let $S$ be the first tick of agreement of the whole block.

**Early merger bound.** There are absolute constants $C_0,C_1>0$ such that, for large $k$ and $t\ge C_0 k$,

$$
  \exp[-C_1(1+k^2/t)]\ \le\ \Pr(S\le t)\
  \le\ \exp[-k^2/(2(t-k))].
$$

In particular the logarithmic cost of an early merger has order $k^2/t$ for $C_0 k\le t\le k^2$. Some blocks of length $2^k$ merge using only $O(k)$ input bits. A single successful residue then works for **every** choice of higher bits. The constants here are existence bounds, unsuitable for predicting the first successful residue.

The motivating comparison is [*Sharp synchronization tails for growing blocks of Collatz trajectories*, rStation 374, Theorems 1–2 and Sections 3–5](https://rstation.ai/problems/collatz/papers/374). We use its real intercepts, sorting, and trapping by extreme clocks, building on [Weaver's block study](https://rstation.ai/problems/collatz/papers/124). That manuscript gives a precise transition law for random translates when $t$ has order $k^2$. When $t/k^2\to0$, its additive $o(1)$ error does not by itself give a lower bound on the small success probability. Here we keep a weighted sum near the two ends of the clock range and repeatedly reduce that range. Each reduction has a fixed conditional chance of success. This avoids subtracting a polynomial error from an exponentially small probability. No priority claim is made.

## 2. Exposing bits and comparing two clocks

Write $\mathcal F_j$ for the bits of $A$ below position $j$. We only condition at $j\ge k$, including stopping times determined by the exposed bits. The affine formula for a given path is

$$
 T^j(A+i)=3^{q_i}A/2^j+R_i,\qquad
 R_i(0)=i,\qquad R_i(j+1)=(3^e R_i(j)+e)/2,
$$

where $q_i=q_j(A+i)$ and $e$ is the next parity bit. The intercept is a nonnegative real rational computed from the prefix. The formula holds on all integer completions. Each path, conditional on the past, has fresh fair parity because the coefficient of the unexposed quotient is odd. This remains true for any one representative selected using the past. Paths need not be independent of one another.

Merge identical pairs $(q_i,R_i)$ into a single class. At a fixed clock, different intercepts differ by at least one, since the endpoint difference is a nonzero integer. The number of classes never increases.

**Equal clocks.** On first equality of two clocks, the endpoint difference $b$ is an exposed integer. The common odd stride in the unused bits makes the first endpoint uniform modulo $2^u$. The [audited all-shifts estimate](../paper/synchronization-audit/README.md) gives

$$
 \Pr(\text{still distinct after }u\text{ more ticks}\mid\text{exposed prefix})
 \ \le\ C\sqrt{(1+\log(1+|b|))/u}.                     \tag{1}
$$

This is the only Collatz probability theorem used as an input to the early merger bound. It applies at the first contact itself. Conditioning further on the future success of a different pair would require justification.

**Different clocks.** Until the first equality, orient the pair so its gap is $a>0$. The endpoints have the relation $Y=3^a X+b$ with $b$ an exposed integer. The next $v$ parity bits agree precisely when $Y-X$ is divisible by $2^v$, by the parity bijection. Since $X$ is uniform in the unused bits, the probability is at most $2^{-\max(0,v-2-\nu_2(a))}$. Here $\nu_2(a)$ counts factors of two. Indeed $\nu_2(3^a-1)\le2+\nu_2(a)$ by factoring successive differences of squares. The mean number of ticks to a change of gap is at most $4+\nu_2(a)$. At a tick on which the parities differ, the fact that they will differ is fixed before reading the next bit, while their order is fair. The gap at its changes is consequently simple symmetric random walk up to equality.

For an interval of integer gaps $[l,r]$ with $0\le l<a<r$, the expected number of visits of this walk to an interior $j$ before exit to either endpoint is

$$
 2\frac{(\min(a,j)-l)(r-\max(a,j))}{r-l}.
$$

This follows by solving the linear difference equation with zero boundary values and a unit source at $j$, or by checking its two linear pieces. Multiply this expected visit count by the holding-time bound at each $j$ and sum. For $l=0$ and $r=\lceil\sqrt u\rceil$, the visits are at most $2a$ per site and $\sum_{j=1}^r\nu_2(j)\le r$. The probability of upper exit is $a/r$. Markov's inequality for elapsed time, and the trivial bound for $a\ge r$, give

$$
 \Pr(\text{no clock equality by }u)\le C a/\sqrt u . \tag{2}
$$

The **upper bound** in Section 1 follows directly. At tick $k$ the block includes one all-even and one all-odd prefix. Choose their indices using the prescribed residue. Their signed gap starts at $k$ and has conditionally centered increments bounded by one. Agreement requires the gap to be zero at $t$. The lower-tail Azuma–Hoeffding inequality gives the stated estimate.

## 3. How many competitors are near the ends?

Let $m,M$ be the current minimum and maximum clock, $g=M-m$, and let $d_i=\min(q_i-m,M-q_i)$. Set

$$
 w(d)=(1+d/1000)^{-3/2},\qquad
 B=\sum_{\text{classes }i}w(d_i)\sqrt{R_i}.
$$

A class with $R_i\ge10^4$ contributes at least $100w(d_i)$ to $B$. At most $10^4$ other classes occur at a single clock by integer spacing. At most two clock values have any given distance from the ends. Since $\sum_{j\ge0}w(j)<\infty$,

$$
 \sum_i w(d_i)\le C+B/100 .
$$

The distance of each old class from the closer end changes by at most one per tick. Its weight therefore grows by at most $(1+1/1000)^{3/2}$. Before identifying duplicates, the conditional mean of the new square root of the intercept is at most

$$
 \frac{1+\sqrt3}{2\sqrt2}\sqrt{R_i}+\frac1{2\sqrt2}.
$$

Combining the bounds and discarding duplicates gives the uniform drift

$$
 \mathbb E(B_{\rm next}\mid\mathcal F_j)\le 0.98 B+C.             \tag{3}
$$

At tick $k$, $R_i\le(3/2)^k(i+1)\le3^k$, so $B\le2^k3^{k/2}$. After another $1000k$ ticks the conditional expected $B$ is bounded by an absolute constant. Choose a fixed large $B_0$ so the probability of $B\le B_0$ is at least $0.99$, and also $C/(1-0.98)<B_0/200$ in (3). The starting range is then at most $1001k$ deterministically.

## 4. One reduction of the range

Consider any exposed history with $B\le B_0$ and current range $g$. Let $\ell$ be a sufficiently large integer satisfying

$$
 \nu_2(j)\le\ell\quad\text{for every positive }j\in[g-2\ell,g+2\ell]. \tag{4}
$$

We show that within $K\ell^2$ more ticks, for an absolute $K$, there is conditional probability at least $1/8$ of one of the following outcomes at a stopping time.

* All classes have merged.
* The range is at most $g-\ell/2$ and $B\le B_0$ again.

The success decision will use only bits exposed by that stopping time. All $o(1)$ errors in this section are uniform in the initial history as $\ell\to\infty$.

### 4.1. Only a limited set can cross an extreme

Mark the classes with $d_i\le D=\ell^{11/10}$, and put $P=\lfloor\ell^{19/10}\rfloor$. From the spacing argument and $B\le B_0$,

$$
 N_{\rm marked}=O(D^{3/2})=O(\ell^{33/20}),\qquad
 R_i=O(D^3)\quad\text{on marked classes}.
$$

Track these original representatives even when some later agree. Throughout $K\ell^2$ steps their intercepts stay below $\ell^{24}$ except with probability $o(1)$. Indeed the one-path square-root estimate in Section 3 bounds each expected square root by $O(1+D^{3/2})$ at every tick. Markov at $\ell^{12}$ and a union over marked paths and times suffice.

Center a path's clock increment after $u$ ticks by subtracting $u/2$. The following bounds hold simultaneously except with probability $o(1)$.

* For the first $P$ ticks each marked path has centered displacement at most $\ell/16$ in absolute value.
* Over the full $K\ell^2$ ticks the bounds are $D/8$ for marked paths and $d_i/4$ for each unmarked path.

For the first estimate use a union bound and the fair-bit tail $2\exp(-c\ell^2/P)$. For the second use $2\exp(-cD^2/(K\ell^2))$ on the marked paths. At distance $j>D$ there are at most $C(1+j)^{3/2}$ initial classes. The tail sum for unmarked paths is bounded by

$$
 CK\ell^2\sum_{j>D}(1+j)^{3/2}\exp(-c j^2/(K\ell^2))=o(1).
$$

Consequently, after the first $P$ ticks the new extrema come from marked paths starting within $\ell/8$ of the original ends. The new gap $a$ differs from $g$ by at most $\ell/8$. Every unmarked path stays strictly between these two selected paths from that selection until the end of the comparison, since $3D/4>D/8+\ell/8$. If the selected paths meet in clock, there can then be no such unmarked path.

### 4.2. Reducing the number of marked paths

Split the marked paths by which initial end is closer, breaking ties arbitrarily. Sort each nonempty group by clock at the start of the stage, breaking ties by initial index. In each list the gaps between neighbors sum to at most $D$. The number of distinct classes at tick $P$ in the marked family is bounded by two plus the number of adjacent comparisons in those lists still distinct. This is just counting runs of identical entries in each original list.

For an initial gap $a_i$, (2) bounds failure to touch by $\lfloor P/2\rfloor$ by $C a_i/\sqrt P$. If the clocks touch by then with both intercepts below $\ell^{24}$ at that contact, (1) bounds the chance of a remaining disagreement by $C\sqrt{\log\ell/P}$. This uses the exposed state at first equality. For each comparison we count only these failures and the late contacts. We discard the single event of any marked intercept exceeding the cap separately. Consequently the expected number of marked classes at $P$, multiplied **inside** the expectation by the indicator that the cap held through $P$, is at most

$$
 2+C D/\sqrt P + C N_{\rm marked}\sqrt{\log\ell/P}
 =O(1+\ell^{3/20}+\ell^{7/10}\sqrt{\log\ell}).
$$

By Markov, there are at most $\ell^{4/5}$ distinct marked classes after this period except with probability $o(1)$. Choose one representative of each and the two current extremes at this time. All these choices use only the past.

### 4.3. Making the two selected clocks approach

If the new gap $a$ is zero, take $H=0$. Otherwise follow the selected gap until it hits $l=\max(0,a-\ell)$ or $r=a+\ell$. Let $H$ be this elapsed time, truncated at $K_1\ell^2$ for a fixed large integer $K_1$. The chance of lower exit without truncation is at least $1/2$. When $|a-g|\le\ell/8$, the positive interior sites lie in (4). On this interval

$$
 \sum_{l<j<r}\nu_2(j)
 \le\sum_{v=1}^{\ell}(2\ell/2^v+1)\le3\ell.
$$

The visit bound in Section 2 is at most $4\ell$ per site. The conditional mean exit time is therefore $O(\ell^2)$ uniformly. Choose $K_1$ so truncation loses at most $1/4$. With conditional probability at least $1/4$ we reach the lower end in time. This statement conditions on the history through $P$ with the stated gap bound, **before** imposing any conditions on future deviations. Take $K=K_1+3$ in Section 4.1.

### 4.4. Turning clock contacts into agreement

Allow $P$ further ticks after $H$. For each marked survivor and either selected extreme, consider the first clock contact starting after the initial pruning, including equality at the selection time. If it occurs by $H$, the probability of missing a balanced merger by $H+P$ is bounded by the probability of failing in the first $P$ ticks after that contact. With intercepts below the cap at contact, this last probability is at most $C\sqrt{\log\ell/P}$ by (1). More precisely, we bound the joint event of an on-time contact with bounded intercepts and a later failure. We do **not** condition on lower exit. The two selected representatives are themselves included, even if their clocks already agree at selection. Over at most $2\ell^{4/5}$ comparisons the loss is

$$
 O(\ell^{4/5}\sqrt{\log\ell/P})=o(1).
$$

At lower exit, every marked survivor which has touched neither selected extreme lies between their current clocks. Clock differences cannot change sign without passing through zero. Unmarked paths are still interior by Section 4.1. Each marked path's centered displacement in the final $P$ ticks is at most $\ell/16$ except on another $o(1)$ event, by the same fair-bit estimate starting at the bounded stopping time $P+H$.

If lower exit is at zero, every remaining path must have touched an extreme, and the two extremes have touched each other. All agree at the end. Otherwise, at the end of the waiting period all marked paths which touched an extreme have merged with it. Those inside the interval at exit have moved by $P/2$ with the stated tolerance. Unmarked paths are between the selected extremes at the final time. Thus the new range is at most

$$
 a-\ell+\ell/8 \ \le\ g-3\ell/4 .
$$

See [the Lean crossing and agreement lemmas](../lean/CollatzClockStrip.lean) for the deterministic order argument.

### 4.5. Preparing to repeat

By (3) and $B\le B_0$ initially, the expected weighted sum at every deterministic tick of this stage is bounded by a constant depending only on $B_0$. The probability that it exceeds $\ell^5$ at the random tick $P+H$ is $O(\ell^{-3})$ by summing over all possible ticks. From a value at most $\ell^5$, iterate (3) for the final $P$ ticks. The conditional chance that the ending sum exceeds $B_0$ is at most

$$
 (0.98^P\ell^5+C/(1-0.98))/B_0<1/100
$$

for all large $\ell$. Combining the $1/4$ lower-exit probability, this loss and the uniform $o(1)$ exceptions proves the asserted $1/8$ bound for some absolute minimum length $L_0$. Only the actual ending range, membership in a single class, and ending $B$ are needed to declare success. Estimates over a longer possible observation window were used to bound the probability of failure and do not reveal future bits to the next stage.

## 5. Paying for gaps divisible by large powers of two

Fix an integer $L_0\le L\le k$. At each stage choose the least $\ell\in\{L,2L,4L,\ldots\}$ satisfying (4). It exists because a positive integer at most $g+2\ell$ has valuation at most $\log_2(g+2\ell)$. Start after Section 3 with $g\le1001k$. As long as the stages succeed the range falls by at least $L/2$ per nonterminal stage. Hence there are at most $1+2002k/L$ stages. The stages of size $L$ cost $O(kL)$ ticks.

Why can we afford the enlarged stages? For $\ell>L$, failure at size $\ell/2$ gives a **positive** integer $j$ within $\ell$ of $g$ divisible by $2^{\ell/2}$. Thus $2^{\ell/2}\le1001k+\ell$, which in particular implies $\ell=O(k)$. At any fixed enlarged size, a given $j$ can account for at most five such stages, since their starting ranges are decreasing and spaced by at least $\ell/2$. There are at most $O(k\,2^{-\ell/2})$ possible positive multiples. All enlarged stages together therefore cost at most

$$
 Ck\sum_{\ell\ge1}\ell^2 2^{-\ell/2}=O(k).
$$

Including the initial $1001k$ ticks, there is an absolute $C_2\ge1$ such that complete agreement occurs by $C_2 k L$ on successful histories. Each stage succeeds with probability at least $1/8$ conditional on all exposed bits of any successful history. Pad the list of stages with automatic successes after termination. Multiplying the conditional bounds gives probability at least $0.99\,(1/8)^{\lceil1+2002k/L\rceil}$. This is a product of lower bounds, with no independence assumption between stages.

Choose $L=\min(k,\lfloor t/(C_2 k)\rfloor)$ and $C_0=2C_2 L_0$. This proves the lower bound in Section 1.

## 6. What grows with the machine?

If $S\le t$ for some block, agreement holds after adding a common $2^t v$ to its members, since the endpoint increment is the same $3^q v$ for every member. This is the part of the result that survives adding arbitrarily many higher bits. It gives a family of intervals that can be certified once. The shared endpoint still depends on the added bits. Nothing here forces that endpoint to reach 1.

## 7. Checks on the argument

* The lower bound holds for each fixed starting residue modulo $2^k$. The argument starts exposing fresh bits only after these $k$ ticks.
* The weighted estimate (3) is needed at **every** restart. A single high-probability event at the beginning followed by a polynomial error subtracted at the end would give no useful bound in the early regime.
* Holding times can be long near a gap divisible by a high power of two. Replacing every holding time by a uniform constant would be unjustified. Section 5 charges these positions separately.
* Simultaneous agreement is stronger than equality of the eventual convergence labels. The upper bound in Section 1 bounds agreement by a specified tick, and says nothing about an upper bound on the number of entirely convergent blocks.

## 8. Scope and reproduction

[CollatzClockStrip.lean](../lean/CollatzClockStrip.lean) proves the deterministic order and contact consequences, including the extreme suffixes of an aligned block. [CollatzBlockAnchors.lean](../lean/CollatzBlockAnchors.lean) proves lifting, visit transfer and an aligned counting inequality, with an example. The [checker](../paper/check-inverse-blocks.py) rebuilds these with their dependencies and prints the axiom lists. Run `python3 paper/check-inverse-blocks.py` at the repository root. This build does not check the stochastic estimates, the real inequalities or the analytic deductions in the [application](one-hit-blocks.md).
