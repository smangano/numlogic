<!-- Draft for MathOverflow. Paste everything below the line "BODY" into the question box.
     Suggested title and tags are listed first. Not posted by Claude. -->

TITLE

Counting integers 2-adically close to a self-similar set of ratio 8/9

TAGS (confirm the exact names in the tag box)

nt.number-theory, ds.dynamical-systems, fourier-analysis, p-adic-analysis, fractals

BODY

Let $C\subset\mathbb Z_2$ be the attractor of the two maps $x\mapsto \tfrac89 x-\tfrac e9$, $e\in\{0,1\}$:
$$C=\Bigl\{-\tfrac19\sum_{j\ge0}e_j\,(8/9)^j \;:\; e_j\in\{0,1\}\Bigr\}.$$
Since $|8/9|_2=1/8$, this is a 2-adic Cantor set of dimension $1/3$, and its reduction mod $8^n$ is a set $\mathrm{Surv}_n$ of exactly $2^n$ residues. Concretely, an integer $s\ge 0$ is within 2-adic distance $8^{-n}$ of $C$ if and only if the recursion
$$8w_{i+1}=9w_i+e_i,\qquad e_i\in\{0,1\},\qquad w_0=s$$
can be run for $n$ steps in integers. Say that $s$ *survives $n$ steps*, and let
$$N(X,n)=\#\{0\le s<X:\ s\text{ survives } n\text{ steps}\}.$$

For $n\ge m$ one has the trivial bound $N(8^m,n)\le 2^m$, because survival of $m$ steps depends only on $s \bmod 8^m$. A random model predicts $N(8^m,m+k)\approx 2^m4^{-k}$, and for $m+k=21$ the true counts follow this down to single digits (for example $4074$ against $4096$ at $k=3$, and $65$ against $64$ at $k=5$).

**Question.** Are there constants $c>0$, $\delta>0$, $A$ such that
$$N(8^m,\,m+k)\le A\,2^{\,m-ck}\qquad\text{for all }1\le k\le\delta m\,?$$
Is this known, or within reach of current methods for self-similar measures or $\times p,\times q$ problems? A reason why it should be as hard as the conjecture below would also be a useful answer.

**Motivation.** The statement that no positive integer lies in $C$ is the case $p/q=9/8$, $S=\{0,7\}$ of a termination problem of Dubickas and Mossinghoff (*Applications of the 3x+1 problem to Mahler's Z-numbers*, Math. Comp. 78 (2009)); it is of the same type as Mahler's $3/2$ problem, and it arises from the Collatz map by grouping odd steps in pairs. I am **not** asking about that conjecture. The question above only asks that integers which stay close to $C$ slightly longer than the trivial range are rare.

**What I know.**

1. *Fourier form.* With $a_j=-8^j9^{-(j+1)} \bmod 8^n$, the uniform measure $\mu_n$ on $\mathrm{Surv}_n/8^n\subset\mathbb R/\mathbb Z$ has
$$\hat\mu_n(h)=\prod_{j<n}\frac{1+e(ha_j/8^n)}{2},$$
and the question follows from $\sum_{|h|<8^k}|\hat\mu_n(h)|\ll 4^k2^{-ck}$ with $n=m+k$. Numerically the sum is about $1+2\cdot 8^k(2/\pi)^n$. The top $k$ factors are a function of $h \bmod 8^k$; by the Chinese remainder theorem the bottom $\approx 0.946k$ factors are, up to a negligible error, a function of $h \bmod 9^{\lfloor 0.946k\rfloor}$. Bounding the remaining factors by $1$ and applying Cauchy–Schwarz to these two pieces gives $4^k2^{0.027k}$, which just misses. Numerically the two pieces are uncorrelated, which would give $2^{1.73k}$. So what is missing is an $L^1$ decoupling of a 2-adic and a 3-adic Riesz product over an interval shorter than their common period.

2. *A 3-adic set against 2-adic residues.* The seeds $s<8^m$ surviving $m$ steps correspond bijectively to their end states $w_m$, which are the $2^m$ integers in $[0,\,9^m+(9/8)^m)$ congruent to $\sum_{i<m}e_i\,9^i\,8^{-(i+1)} \pmod{9^m}$. Then $N(8^m,m+k)$ counts those $w_m$ whose residue mod $8^k$ lies in $\mathrm{Surv}_k$, a set of density $4^{-k}$.

3. *A small unconditional gain.* If $m\bmod 8\in\{3,4,5,6\}$ then $N(8^m,m+1)\le 2^{m-1}$. (Two survivors less than $8^m$ apart whose label words first differ at index $m-1$ have difference $d=8^{m-1}a$ with $a\in\{1,-7\}$, and the difference recursion $8d_{i+1}=9d_i+\varepsilon_i$, $\varepsilon_i\in\{-1,0,1\}$, then forces $m\bmod 8\in\{7,0,1,2\}$.) More generally, for $t\le m$, any $8^m$ consecutive integers contain at most $2^{m-t}\,W_u(t,t+k)$ survivors of $m+k$ steps, where $u=9^{-(m-t)}\bmod 8^{t+k}$ and $W_u(t,n)$ is the largest number of points of $u\cdot\mathrm{Surv}_n \bmod 8^n$ in a cyclic window of length $8^t$. This gives a constant-factor gain for most residue classes of $m$, but nothing exponential in $k$.

4. *A uniform version is false.* For every $(t,k)$ with $t+k\le 7$, some unit $u\equiv1\pmod 8$ has $W_u(t,t+k)=2^t$ (computed). So one cannot hope for non-concentration of every unit multiple of $C$; a proof has to use that the multiplier is a power of $9$.

**Why the results I know do not seem to apply.** Shmerkin's $L^q$-dimension theorem and Wu's theorem on $A\cap(uB+v)$ need $A$ to be $\times p$-invariant and $B$ to be $\times q$-invariant. Here the sets are invariant only under the single map of ratio $9/8$ (2-adically) or $8/9$ (3-adically), and under neither $\times8$ nor $\times9$. The atoms in item 2, before the 3-adic twist, are those of the real Bernoulli convolution with parameter $8/9$, but what is needed is their distribution after multiplication by a 3-adic unit. Large-sieve and additive-energy arguments return exactly the trivial bound, since differences of survivors obey the same recursion with labels in $\{-1,0,1\}$.

**More specific questions.**

- Do Hochman's inverse theorem, Shmerkin's $L^q$ method or discretized sum–product estimates extend to self-similar sets in $\mathbb Z_p$ whose contraction ratio is a rational number that is not a power of $p$, when one counts rational integers of bounded size near the set?
- Is there an $L^1$ bound, better than Cauchy–Schwarz, for $\sum_{h<H}\prod_i|\cos(\pi h/2^{a_i})|\prod_j|\cos(\pi h/3^{b_j})|$ when $H$ is shorter than the common period?

Scripts reproducing every number above (Python 3 with numpy) are in the folder `claude-fourier/` of https://github.com/smangano/numlogic, with a longer note in `paper/specialist-question.md`. The computations and the note were prepared with the help of AI assistants; I have checked the statements labelled as proved.
