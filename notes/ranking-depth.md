# How much of a Collatz orbit can a fixed state budget cover?

*17 December 2026. [Lean bounds](../paper/heads434/DepthBounds.lean) · [Concrete budgets](../paper/heads434/DepthExample.lean) · [Rebuild](#verification)*

A family of **18 finite readers with 588 states in total** can certify a strict decrease in at least one of its rankings for every distinct pair of values up to **232,792,559** shortcut ticks apart. This holds for every positive starting integer. At the next depth it misses some pairs. We can say exactly which ones.

The construction uses a simple fact about binary notation. One tick can change the length of the number by at most one. Most of the lower bound would work for any machine with this property, even a machine that runs forever.

## The question and the answer

Let $T$ halve even inputs and take odd $x$ to $(3x+1)/2$. Each ranking has a transitive, well-founded strict comparison $R(x,y)$, meaning $y$ ranks below $x$. A one-way finite-state machine reads the canonical binary inputs low bit first. The two heads move independently. The precise [reader model](../lean/SmallMachineRankHeads.lean) permits nondeterminism, with acceptance only after both tapes have been consumed.

A family **covers depth $r$** if for every positive $x$ and every $1\le t\le r$ with $T^t(x)\ne x$, at least one member accepts $(x,T^t(x))$. We can start at any point on any orbit. The family stays fixed, but the member certifying the decrease may change from pair to pair. The exclusion of equal endpoints is essential because a strict order cannot compare a point to itself. We run the shortcut map without stopping at 1. Thus the bound also covers distinct pairs before a stopping time.

The [Lean definitions](../paper/heads434/DepthBudget.lean) distinguish three budgets. Each depth is the **maximum** over all eligible families. [Finiteness and attainment](../paper/heads434/DepthUpper.lean) are part of the proof. The quantity $L_M$ below is the least common multiple of $1,\ldots,M$.

| Maximum depth | Cost convention | Proven lower bound |
|---|---|---|
| $D_2(3m+4)$ | At most two readers, each with at most $3m+4$ states | $m-1$ |
| $D_{\max}(3M)$ | Any finite number of readers, each with at most $3M$ states | $L_M-1$ |
| $D_\Sigma(6+6M\pi(M))$ | Total states across all readers, with $\pi(M)$ primes through $M$ | $L_M-1$ |

Here $m,M\ge1$. For a common budget $Q$, both $D_2(Q)$ and $D_\Sigma(Q)$ are bounded above by $D_{\max}(Q)$. The two-reader construction costs $6m+8$ in total.

**Upper bounds.** For all three conventions the [elementary proof](../paper/heads434/DepthUpper.lean) gives a fully explicit finite cap using only integer inequalities. With a [published estimate on logarithms](#using-the-published-estimate), the general range in the exponent is

$$
\Omega(Q)\ \le\ \log(1+D_{\max}(Q))\ \le\ O(Q^2).
$$

For the total budget we have $\log(1+D_\Sigma(Q))=\Omega(\sqrt{Q\log Q})$ and the same quadratic upper estimate. The two-reader lower bound is linear in depth itself. These ranges leave a gap. For comparisons that use only the two lengths when the lengths differ, we [close the gap in exponential order](#when-width-is-the-only-information-used-between-different-widths).

## A six-step example

Give each integer its binary length. A reader can compare lengths modulo 2, and another can compare them modulo 3. Use each comparison in both directions. Add two more readers for integers of equal length, one comparing numerical values in increasing order and one in decreasing order.

A pair with different lengths is missed exactly when the length difference is divisible by both 2 and 3. The smallest positive such difference is 6. The six readers therefore cover the first five ticks from every positive input.

```text
value      128   64   32   16    8    4    2
width        8    7    6    5    4    3    2
width mod 2  0    1    0    1    0    1    0
width mod 3  2    1    0    2    1    0    2
```

At tick six both residues have returned to their starting values. Since the widths differ, the equal-width readers also reject. The orbit has made six consecutive decreases in ordinary value.

### Why these comparisons are legitimate ranks

Within a fixed width there are only finitely many positive integers. Either strict numerical order there is well-founded, even though ordering **all** integers by increasing value would permit an infinite ascending chain. A [three-state reader](../paper/heads434/DepthSame.lean) compares equal-width inputs in lockstep. Its states remember whether the most significant difference seen so far favors the first word, favors the second, or has yet to occur.

For modulus $m$, each [residue comparison](../paper/heads434/DepthWidth.lean) costs $3m$ states. Independently skip whole blocks of $m$ on either tape. Guess where the remainders start. To recognize final lengths $j<i<m$, consume a first-tape symbol alone, then at most $m-2$ further first-tape symbols with optional second-tape symbols. Since both tapes must finish, a successful guess certifies the desired strict inequality. Swap the tapes for the opposite orientation.

For **two rankings**, merge each equal-width comparison with one residue comparison. An edge either changes the residue strictly or preserves the exact width and makes a strict numerical change. Transitivity follows by considering those cases. An infinite chain would eventually have constant residue, then constant width, which is impossible. The [union reader](../paper/heads434/DepthUnion.lean) costs a single additional start state. The [two-reader theorem](../paper/heads434/DepthLower.lean) therefore charges $3m+4$ per reader.

### Why we can reach such large depths

Use only the [largest powers of each prime](../paper/heads434/DepthPrimes.lean) that fit under $M$. Write $b_p=p^{\lfloor\log_p M\rfloor}$. Their product is $L_M$. The residues distinguish every nonzero length difference smaller than $L_M$. Share the two equal-width readers across all primes. The family has $2+2\pi(M)$ members and **exact** total cost

$$
6+6\sum_{p\le M} b_p\ \le\ 6+6M\pi(M).
$$

| $M$ | Readers | Largest reader | Total states | Exact last covered depth for this family |
|---:|---:|---:|---:|---:|
| 3 | 6 | 9 | 36 | 5 |
| 5 | 8 | 15 | 78 | 59 |
| 19 | 18 | 57 | 588 | 232,792,559 |
| 49 | 32 | 147 | 2,670 | 3,099,044,504,245,996,706,399 |

[Lean verifies the two large examples](../paper/heads434/DepthExample.lean) using integer computations in the kernel. The general [family theorem](../paper/heads434/DepthFamily.lean) proves that the first missed depth is exactly $L_M$. A witness is $2\cdot 2^{L_M}$ followed by $L_M$ halvings to 2.

**Which seeds fail first?** Claude's [experiments](../claude/review/checks/coverage_depth.py) suggested a more precise description. [Lean proves](../paper/heads434/DepthFirst.lean) that at $L=L_M\ge3$, among distinct pairs the family misses exactly the seeds divisible by $2^L$. A nonzero undetected width difference at tick $L$ must be $+L$ or $-L$. Three consecutive ticks cannot add three bits. Indeed $T(x)+1\le 3(x+1)/2$, and $(3/2)^3<4$. A loss of $L$ bits in $L$ ticks requires every tick to be even. The number of distinct-endpoint misses among all positive seeds through $X$ is therefore $\lfloor X/2^L\rfloor$. This counts seeds without a stopping cutoff.

For growth rates, Mathlib's [Chebyshev estimates](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Chebyshev.lean) give $2^M\le(M+1)L_M$ and $\pi(M)=O(M/\log M)$. [DepthBounds](../paper/heads434/DepthBounds.lean) checks the finite inequalities and the asymptotic cost of the construction. Taking $M=\lfloor Q/3\rfloor$ gives the per-reader exponential lower bound. For total cost, take $M=\lfloor c\sqrt{Q\log Q}\rfloor$ with a sufficiently small fixed $c>0$. Then $M^2/\log M$ is at most a constant times $c^2 Q$ for large $Q$. This last inversion is a hand argument.

## When width is the only information used between different widths

Suppose a ranking may inspect every bit when the widths are equal, but for **unequal** widths its answer depends only on the widths. Call the greatest depth with this restriction $D_{\rm width}(Q)$ under the per-reader convention. Our prime-power family qualifies. [Lean proves](../paper/heads434/DepthWidthCap.lean)

$$
L_M-1\le D_{\rm width}(3M)<2L_{3M}\le 2^{24M+1}.
$$

The upper bound uses a genuine Collatz orbit. Write $L=L_Q$ and start with enough ones that the first $2L$ ticks are odd. Since $3^2>2^3$, the orbit gains at least $L$ bits. Width changes by at most one, so at some tick through $2L$ it gains exactly $L$ bits. Any eligible reader accepting this pair has to accept the pair of all-ones words of the very same widths. The [leading-ones lemma](../paper/heads434/TailReject.lean) forbids that, since the extension length is divisible by every integer through $Q$. We can choose both widths as large as needed.

Consequently $\log(1+D_{\rm width}(Q))=\Theta(Q)$. The [Level 2 result](ranking-ends.md) extends this exponential order to readers using any fixed number of bits at both ends of unequal-width words. The upper bound is independent of both window sizes.

## Upper bound for arbitrary rational rankings

For a per-reader budget $Q$, set

$$
D=L_Q,\qquad a=2Q^2+1,\qquad A=2D(4\cdot2^a+1).
$$

Here $D$ denotes an integer modulus. The depth function is written with a subscript. The two upper bounds for general readers have different inputs.

| Assumptions | Upper bound |
|---|---|
| [Integer arithmetic alone](../paper/heads434/DepthUpper.lean) | $D_{\max}(Q)<3DA\,3^A$ |
| [Assuming `LogGap C`](../paper/heads434/DepthLog.lean) with $C\ge1$ | $D_{\max}(Q)<C\,2^{19Q^2+37}$ |

Lean checks the first bound and the implication in the second row. The [published estimate](#using-the-published-estimate) supplies the second hypothesis outside Lean.

This is a bound on the **first** failure. It does not quantify the spacing of all future failures. The earlier [bounded-gap theorem](finite-ranking-cover.md) establishes that separately.

We use the same orbit construction as before. Find positive $s,e$ with $D\mid e$ and

$$
1<\frac{3^s}{2^{s+2e}}<1+\frac{1}{4\cdot2^a}.
$$

[The orbit lemma](../paper/heads434/SyncWitness.lean) produces arbitrarily large seeds for which $s$ odd ticks followed by $e$ even ticks append $e$ leading ones to a word already beginning with at least $a$ ones. The [reader lemma](../paper/heads434/TailReject.lean) rejects this pair for every transitive well-founded reader with at most $Q$ states. The quadratic threshold is [necessary for arbitrary shared low bits](ranking-tail-threshold.md). For two words made entirely of ones, $Q$ high ones already suffice. The [actual orbit counterexample](ranking-orbit-threshold.md) proves the same quadratic order is necessary even for shared words that arise on Collatz orbits. Whether we can always select a favorable pair of run lengths sooner remains open. The [shortening proof](../paper/heads434/TailPeriod.lean) finds disjoint output loops and removes a group with total length divisible by a reserved loop length. This replaces the earlier cubic count of states, input positions and residues.

### Pricing the near equality

[DepthWindow](../paper/heads434/DepthWindow.lean) divides the normalized powers of three into $A$ bins. A repeated bin gives $1\le b\le A$ and a ratio $3^b/2^d$ close to one on either side. The troublesome case is $3^b<2^d$. Start at $3/2$ and multiply by the ratio until the next multiplication would cross one. The last value above one is close enough.

Suppose an integer $K$ satisfies

$$
3^b\le K(2^d-3^b)\qquad(1\le b\le A,\quad 3^b<2^d).
$$

The crossing takes at most $K$ multiplications, by Bernoulli's inequality applied to the reciprocal. The resulting near equality has numerator $3^m$ with $m\le AK$. Raising it to power $2D$ enforces the divisibility condition while retaining the required precision. This gives $s+e\le3DAK$. The elementary choice $K=3^A$ uses only the fact that distinct integer powers differ by at least one.

### Using the published estimate

[Fan, Queffélec and Queffélec, Theorem 2.1, pp. 70–71](https://ems.press/content/serial-article-files/47663?nt=1#page=11) give a Diophantine estimate for $\alpha=\log 2/\log 3$. In their convention $\lVert d\alpha\rVert\ge c\,d^{-\rho}$ for every positive integer $d$ and some $c>0$, with $\rho=4.117<5$. Their definition covers all $d\ge1$, including the small values. Here the norm is distance to the nearest integer. If $d\log 2>b\log 3$, then

$$
d\log 2-b\log 3\ \ge\ (\log 3)\lVert d\alpha\rVert\ \ge\ c(\log 3)d^{-5}.
$$

Thus an integer $C\ge1$ independent of $Q$ makes $C d^5(d\log 2-b\log 3)\ge1$. **This is the external input.** [DepthLog](../paper/heads434/DepthLog.lean) states it explicitly as `LogGap C`. From there Lean uses $\log z\le z-1$ for $z=2^d/3^b$. For $d\le2b$ this gives $K=C(2A)^5$. For $d>2b$ the ratio already exceeds two. Substitution gives the simpler bound

$$
D_{\max}(Q)<C\,2^{19Q^2+37}.
$$

The constant here is existential. The purely integer bound above supplies a numerical formula without it. The published logarithm theorem is not formalized in this repository.

## What is still open?

The exact optimum for arbitrary comparisons is unknown. The fact that nearly all orbits in a finite sample are covered can tell us very little about the first missed depth across all positive integers. Even our explicit family first fails on a set of density $2^{-L}$ at depth $L$. The main structural question is whether reading the bits inside unequal-width words can improve the exponential **order** of coverage.

These are bounds on a proof technique. Covering every **distinct** pair through a finite depth cannot exclude a return to the starting value or establish termination. The more general setting of nontransitive well-founded relations in [Podelski and Rybalchenko's transition-invariant theorem](https://swt.informatik.uni-freiburg.de/berit/papers/transition-invariants.pdf) remains outside the independent-head result.

## Verification

Run from the repository root with Python 3, Git and Elan.

```sh
python3 paper/check-head-transfer.py --finite-cover
```

This checks the finite-family results and the depth modules with Lean and Mathlib 4.34.1. For an already built checkout used in [the earlier verification](independent-heads.md#7-what-can-be-replayed-in-lean), add `--arctic PATH --offline --jobs 4` to reuse its package cache. This excludes the Arctic library from the Lean search path. The standalone offline rebuild, including [Level 2](ranking-ends.md) and the [actual orbit example](ranking-orbit-threshold.md), compiled 53 modules and 21 local dependencies and audited 172 public theorems. Only `propext`, `Classical.choice` and `Quot.sound` occurred. A successful audit of a theorem with an explicit hypothesis checks the implication, leaving that hypothesis visible.
