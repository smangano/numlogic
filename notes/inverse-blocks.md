# Where does the inverse tree of 1 reach?

**Follow-up.** The [one-hit test](one-hit-blocks.md) strengthens the positive fraction below to entirely fast blocks and derives a consequence for hypothetical nonconverging blocks. It uses a [written estimate for early mergers](early-block-mergers.md). The density-one question remains open.

**The short-block question is still open.** The inverse tree contains the integers that reach 1. Truncating it at depth $8n$ in ordinary Collatz steps gives a finite, testable set. Which leading bit patterns occur among its members in $[2^n,2^{n+1})$?

The strongest conclusion here is a **written argument for review**. In every subinterval of length at least $2^n/n^{0.12}$, a fixed positive proportion of the short blocks have nearly every member in the tree. We can even specify one member in advance, the first odd integer in each block, whose visit times represent almost the entire block on average. We need the proportion of well-covered blocks to tend to one. Section 5 explains why the estimates used here leave that step open.

[Lean](#6-reproduction-and-scope) verifies the finite block inequalities, the deterministic comparison of two low-bit patterns and how visits to 1 transfer. The asymptotic arguments combine those facts on paper with the [rebuilt synchronization bound](../paper/synchronization-audit/README.md) and [Mazur's predecessor estimates](../paper/mazur-audit/README.md).

## 1. How much coverage is enough?

Let $X=2^n$, $s=\lfloor\sqrt n\rfloor$ and $H=2^s$. Split $[X,2X)$ into aligned blocks

$$
 B_q=\{Hq+r:0\le r<H\},\qquad 2^{n-s}\le q<2^{n+1-s}.
$$

Each block fixes the high bits $q$. An integer is **fast** if it reaches 1 within $8n$ ordinary steps. Let $p_q$ be the fast fraction in its block. Call the block **poor** if $p_q<n^{-1/8}$. Let $P_n$ be the fraction of poor blocks and $S_n$ the fraction of all seeds missing the deadline. A late arrival counts as a miss.

A shortcut $T$ halves an even value and sends an odd $x$ to $(3x+1)/2$. A meeting is **balanced** at tick $t$ when the endpoints and numbers of odd shortcuts both agree. It then persists. Two seeds at least $2^t$ cannot visit 1 before shortcut $t$. Hence a balanced meeting at tick $t$ gives identical ordinary visit times, including the case of no visits. [Lean proof](../lean/CollatzInverseClock.lean)

The synchronization estimate says that for each shift $0<d<H$, at most $O(X\sqrt{(s+1)/n})$ starts in the entire interval disagree with their translate on the fast label. Indeed the interval is a complete period of the balanced-meeting test at tick $n$. A block with $a$ fast seeds has $a(H-a)$ unordered mixed pairs. Each has a positive shift below $H$. Summing over shifts and dividing by $XH$,

$$
 \mathbb E_q[p_q(1-p_q)]=O(n^{-1/4}).
$$

On a poor block $|1-(1-p_q)|<n^{-1/8}$. On a nonpoor block $1-p_q\le n^{1/8}p_q(1-p_q)$. Thus

$$
 \boxed{|P_n-S_n|=O(n^{-1/8}).}
$$

[Lean checks the finite inequalities](../lean/CollatzBlockMix.lean), using an integer threshold $\lceil H n^{-1/8}\rceil$. There is no independence assumption.

**What this costs.** Showing $P_n\to0$ would force density one for the fast deadline, and conversely. Summing the dyadic misses gives density zero for all nonconverging seeds, including at cutoffs partway through an interval. A counterexample has a nonconverging iterate coprime to 3, since an odd shortcut removes divisibility by 3 and a positive seed cannot halve forever. [Mazur's fixed-target theorem](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/) would give a positive lower density of predecessors for that iterate. This contradiction would prove convergence. The reduction demands much more than a positive *mean* for $p_q$.

## 2. The first odd member represents the block

Pick two low patterns $r,r'<2^s$ **before** choosing their common high part $q$. Write $m=n-s\ge1$ and $k,k'$ for their odd counts through $s$ shortcuts. The counts depend only on the patterns. For $q$ uniform in $[2^m,2^{m+1})$, let $D$ be the probability of failing to meet in balance by tick $n$. Write $g=|k-k'|$.

**Written bound.** With an absolute $C$,

$$
 \frac34\min\left(1,\frac{g}{2\sqrt m+1}\right)
 \ \le\ D\ \le\
 C\frac{\sqrt{s+1}+g}{\sqrt m}.
$$

In particular, for $s=o(n)$, balanced agreement by $n$ has probability tending to one **if and only if** $g=o(\sqrt m)$.

**Upper bound.** After $s$ shortcuts the first endpoint is $3^kq+b$, with $b=T^s(r)$ and $0\le b<3^k$. The upper bound follows by applying the same affine parity word to $r-2^s<0$, whose iterates stay negative. The second endpoint has the analogous form. Remove each $b$ by comparing against $3^kq$ for $m$ further ticks. Odd multiplication permutes residues modulo $2^m$, so the [all-shifts estimate](../paper/synchronization-audit/README.md) bounds the cost of each comparison by $O(\sqrt{(s+1)/m})$.

For each $j$ between the two weights put $z=3^j q$. Compare $2z$ and $2z+1$ through $m+1$ ticks, and $3z$ and $3z+2$ through $m$. The first test samples the even half of a period and costs at most twice the unrestricted error. The second samples a whole period. These fixed shifts cost $O(1/\sqrt m)$ per link. After the first step the first comparison reads $z$ versus $3z+2$, with one odd tick already spent on the latter. On success the second comparison replaces $3z+2$ by $3z$. In this way the difference in previously spent odd ticks is exactly accounted for. [Lean proves the deterministic chain](../lean/CollatzSuffixBridge.lean). The links all end at the same remaining horizon $m$. A union bound suffices.

**Lower bound.** The two final odd counts have marginal laws $k+\operatorname{Bin}(m,1/2)$ and $k'+\operatorname{Bin}(m,1/2)$. This follows from the odd stride and the [parity bijection](../lean/CollatzDescent.lean). They need not be independent. Their probability of differing is at least the difference of their cumulative probabilities at any cut. The best cut captures $g$ consecutive binomial masses at the center. Chebyshev places at least $3/4$ of the mass in at most $2\sqrt m+1$ central positions. Unimodality gives the stated bound.

**Two opposite choices.** The low word $r=1$ has $k=\lceil s/2\rceil$ since $1\to2\to1$. A uniformly chosen $r'$ gives $k'\sim\operatorname{Bin}(s,1/2)$. Therefore $\mathbb E g\le(\sqrt s+1)/2$. The first odd member $Hq+1$ shares the endpoint and odd count of a random member by tick $n$, except with probability $O(n^{-1/4})$ for the proposed $s$. In particular,

$$
 \mathbb E_q\left|p_q-\mathbf1_{\{\tau(Hq+1)\le8n\}}\right|=O(n^{-1/4}).
$$

Here $\tau$ is the ordinary first visit time. Replacing the representative by $Hq$ gives $k=0$, and $k'/\sqrt m\to1/2$ in probability. The lower bound then gives a limiting failure probability of at least $3/16$ for **balanced agreement by tick $n$**. This does not assert a difference in eventual convergence or even in fast labels.

These estimates concern two specified suffixes with a common quotient. Related online manuscripts study [eventual labels for fixed affine starts](https://rstation.ai/problems/collatz/papers/355), [hitting-time distributions in a residue class](https://rstation.ai/problems/collatz/papers/322), and [simultaneous agreement of every member of a randomly shifted block](https://rstation.ai/problems/collatz/papers/374). The argument here uses the two-start synchronization bound alone. We make no priority claim.

## 3. A positive fraction of nearly full blocks in every long interval

The [rotation argument](inverse-rotation.md) supplies $c>0$ such that every integer interval $I\subseteq[X,2X)$ of length at least $X/n^{0.12}$ contains at least $c|I|$ seeds reaching 1 by $10.46\ln x$, hence by $8n$ for all sufficiently large $n$. On a subsequence it reaches lengths $C'X/\sqrt n$. Its idea is to compare a seed with its triple, rescaled by powers of two into the original range. Each successful comparison saves ordinary steps. Repeated rescaling moves the logarithm of the seed around the unit circle.

**Localization.** Drop the two possibly incomplete blocks on the boundary of $I$. The remaining quotients form an interval of length $L\gg 2^m/\sqrt n$ on either scale above. Repeat the upper-bound proof of Section 2 with $\ell=\lfloor m/2\rfloor$ remaining ticks. Every odd stride runs through complete periods of size $2^\ell$, followed by less than one period. The even-stride test uses the same period in $q$. The discrepancy per test is at most $2^\ell/L$, exponentially small even after $s+2$ tests. Agreement by $s+\ell$ persists to tick $n$.

Consequently the mean discrepancy of the first odd label from the block fraction is still $O(n^{-1/4})$ on **each** such interval. The proportion of fast first odd members is at least $c-o(1)$. Markov's inequality shows that all but $O(n^{-1/8})$ of the blocks have discrepancy at most $n^{-1/8}$. Hence at least a fixed positive fraction of the complete blocks in every $I$ have **both** a fast first odd member **and** $p_q\ge1-n^{-1/8}$. The constants are uniform. This conclusion permits another positive fraction to be almost empty.

## 4. Fixing high and low bits together

There are constants $\eta,c'>0$ such that one can also prescribe **any** $k\le\eta n$ low input bits within any $I$ of length at least $X/n^{0.12}$ from Section 3 and retain at least a fraction $c'$ of fast completions by $8n$. The slack in this deadline matters.

For a residue $a$ modulo $2^k$ write $x=a+2^k u$ for the $L$ eligible seeds. The quotients $u$ are consecutive and $L\asymp |I|/2^k$. If the prefix has $p$ odd steps, its endpoints are $y=b+Mu$ with $M=3^p$, $0\le b<M$. The intervals $[y,y+M)$ tile a single interval $J$ of length $ML$. Its lower endpoint is comparable to $Y=MX/2^k$. Its relative length is comparable to $|I|/X$.

For the all-width claim $|I|\ge X/n^{0.12}$, split $J$ at dyadic boundaries and keep a largest piece. There are at most three pieces for large $n$. Its dyadic exponent $w$ satisfies $w\asymp n$, and its relative length is at least a constant times $n^{-0.12}$. This exceeds the [rotation theorem's](inverse-rotation.md) required $Cw^{-1/(2\cdot4.117)}$ eventually because $1/(2\cdot4.117)>0.12$. Thus at least a fixed fraction $\lambda>0$ of $J$ reaches 1 by $10.46\ln v$.

For each $0\le j<M$, synchronize $y$ and $v=y+j$ at horizon $\lfloor n/3\rfloor$. If $\eta<1/3$, the odd stride over $L$ quotients gives complete periods with an exponentially small remainder. The error is $O(\sqrt{(1+k)/n})$, uniformly in $j$. Choose $\eta$ small enough to leave at least $\lambda/2$ of all pairs $(u,j)$ fast and balanced. Both starts exceed $2^{\lfloor n/3\rfloor}$, so their ordinary visit times agree. A single $x$ accounts for at most $M$ pairs. Finally $v\le 3X(3/2)^k$ and

$$
 \tau(x)\le k+p+10.46\ln v
 \le (10.46\ln2)n+(2+10.46\ln(3/2))k+10.46\ln3 <8n
$$

after reducing $\eta$ again. This combines the earlier [low-bit transfer](fast-entry-residue-classes.md) with the new high-interval estimate. It makes no claim at the subsequence scale for simultaneous restrictions.

## 5. Why even the clock saving leaves a gap

Here is a test of the argument. Can the population estimates and the rotation saving alone rule out half the blocks being empty? **No.** At each large width we construct artificial visit times on $[X,2X)$ with the following properties.

* In every interval of length at least $X/\sqrt n$, even after specifying any $k\le\eta n$ low bits for a fixed $\eta<1$, the fast proportion is $1/2+o(1)$ uniformly.
* All but an exponentially small fraction of the short blocks have identical times throughout. Half the blocks, up to $o(1)$, have infinite time throughout.
* For all but $O(1/n)$ of the angles, rotation saves exactly $1+b$ steps whenever the starting time is finite. Infinite times remain infinite on the same good set.

**Construction.** As in the [rotation proof](inverse-rotation.md), put $\alpha=\log_2 3$, $R\theta=\{\theta+\alpha\}$ and $b=\lfloor\theta+\alpha\rfloor$. We need a signed integer $h$ with $n\le |h|\le n^{O(1)}$ and $\delta=\{h\alpha\}\in[1/n,2/n]$. By pigeonholing there is a signed $d$ with $1\le |d|\le n^2$ and $0<\epsilon=\{d\alpha\}\le n^{-2}$. The same irrationality estimate used in the rotation proof gives $\epsilon\gg |d|^{-4.117}$. Take $h=d\lceil1/(n\epsilon)\rceil$. This gives both bounds on $|h|$ and the claimed $\delta$.

Write $u=\{h\theta\}$. Assign the time

$$
 F(\theta)=
 \begin{cases}
 \lfloor 6n+\theta-(1+\alpha)u/\delta\rfloor,&0\le u<1/2,\\
 \infty,&1/2\le u<1.
 \end{cases}
$$

All finite times are positive and below $10.46\ln X$ for large $n$. Rotation advances $u$ by $\delta$ modulo one. Except when this increment crosses $1/2$ or 1, of total measure $2\delta$, the membership is unchanged. On the finite part the expression inside the floor changes by

$$
 (\alpha-b)-(1+\alpha)=-1-b.
$$

As this is an integer, the saving is exact. Give an integer $x$ the time $F(\log_2(x/X))$. Evaluating the time of $\lfloor X2^\theta\rfloor$ perturbs the angle by $O(1/X)$. There are $O(n|h|)$ jumps of the time function, so rounding at either end of the comparison costs at most $O(n|h|/X)$ additional angular mass. Each jump spoils at most one complete short block. For a shift $0\le j<H$, at most $O(n|h|H)$ integer starts can change time, allowing also for the edge of the interval.

**Counting.** On every angular period of length $1/|h|$ exactly half the angles have finite time. Weighting by $dx/d\theta=(\ln2)X2^\theta$ gives an error $O(X/|h|)$ on any interval, by summing the variation of this increasing weight times the period length and allowing two incomplete periods. In a fixed residue class modulo $2^k$, integer rounding costs $O(|h|)$ counts over all the finite arcs. Thus the error in the fast proportion on $I$ is

$$
 O\left(\frac{X}{|h|\,|I|}+\frac{|h|2^k}{|I|}\right)=o(1)
 \qquad (|I|\ge X/\sqrt n).
$$

Taking $I=[X,2X)$ and $k=0$ proves the half-empty conclusion because all but a vanishing fraction of blocks are unanimous. The construction is related to the use of [towers for irrational rotations](https://link.springer.com/article/10.1007/s00013-021-01683-0). The explicit formula keeps track of the integer saving.

**Limit of the test.** These artificial times are chosen separately at each width. They need not obey the exact Collatz recurrence, its inverse edges, or its arithmetic constraints on endpoint values. This example only rules out deductions from the listed estimates alone. A successful continuation would need additional information, for example a constraint on which blocks can remain empty across successive widths.

## 6. Reproduction and scope

Run from the repository root with the pinned Lean toolchain, Python 3 and a C++17 compiler supporting `unsigned __int128`.

```sh
python3 paper/check-inverse-blocks.py --experiments
```

The [checker](../paper/check-inverse-blocks.py) builds eight modules in a fresh temporary directory with warnings treated as errors. It inspects the axiom dependencies of 33 public theorems, including the original 16 in [CollatzBlockMix](../lean/CollatzBlockMix.lean), [CollatzSuffixBridge](../lean/CollatzSuffixBridge.lean) and [CollatzInverseClock](../lean/CollatzInverseClock.lean), and 17 in [CollatzClockStrip](../lean/CollatzClockStrip.lean) and [CollatzBlockAnchors](../lean/CollatzBlockAnchors.lean). The permitted list is `propext`, `Classical.choice` and `Quot.sound`. Omit `--experiments` for the Lean checks alone. This build covers the finite and deterministic arguments. Sections 1–5 still use written deductions, including the distributional bounds and the rotation estimate. The two earlier audits linked at the top have separate builds.

**Exact census.** The [C++ program](../paper/inverse-blocks.cpp) builds the inverse tree of 1 inside $[1,2^{20}]$ by breadth-first search, using $2y$ and the positive odd integral predecessor $(y-\sigma)/3$ for sign $\sigma=\pm1$. For unknown starts it follows the forward path with checked arithmetic, allowing excursions beyond the box. It cross-checks against direct iteration on every seed for $n\le16$ and every multiple of 4093 thereafter. A block with $a$ fast seeds is poor exactly when $na^8<H^8$.

At $n=25$ there are 33,554,432 starts, 1,048,576 blocks of 32, and 200 ordinary steps available. A poor block has at most 21 fast seeds.

| Ordinary odd rule | Fast seeds | Poor blocks | Empty blocks | Full blocks |
|---|---:|---:|---:|---:|
| $3x+1$ | 21,233,550 | 529,995 | 8,336 | 47,681 |
| $3x-1$ | 9,200,363 | 961,176 | 180,822 | 1,398 |

The minus rule supplies a control with a known alternative shortcut cycle $5\to7\to10\to5$. An empty block in either row only means no visits to **1 by the deadline**. The [full census](../paper/inverse-blocks.csv) includes $\sum a(H-a)$, two balanced agreement counts and the number of fast-label disagreements with the central representative. The central suffix is 1 for plus and $H-1$ for minus, the low bits of $-1$ under sign reflection. Zero denotes the first member of each block.

**Large-width samples.** For plus at $n=25$, zero actually wins the balanced comparison, about 18% against 12% for the first odd member. Section 2 is asymptotic. A [second program](../paper/sample-block-anchors.py) samples a uniform high part and a uniform low part with a fixed pseudorandom seed and compares both representatives with that same start at shortcut $n$. It uses 12-bit affine steps and checks direct iteration on the first eight sampled starts per row. These are [counts of balanced agreements](../paper/sample-block-anchors.csv), independent of whether 1 is ever reached.

| $n$ | Suffix bits | Trials | First odd | Zero suffix |
|---:|---:|---:|---:|---:|
| 64 | 8 | 10,000 | 1,665 | 1,237 |
| 256 | 16 | 10,000 | 2,697 | 1,530 |
| 1,024 | 32 | 10,000 | 4,323 | 2,315 |
| 4,096 | 64 | 5,000 | 3,078 | 1,671 |
| 16,384 | 128 | 2,000 | 1,496 | 771 |
