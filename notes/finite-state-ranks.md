# How long must a finite-state score wait for a drop?

The [Boolean machine](boolean-machines.md) reads the rightmost bit of its current input at each tick. Two consecutive odd readings occur exactly when the two lowest bits are both `1`. A natural way to limit these events is to scan the **entire finite word** and assign it a score. One might charge for long runs, give discounts for nearby zeros, track a carry, and wait for the score to fall at a time chosen separately for each input.

There is a limitation even if the scan uses arbitrarily many states and the waiting time grows with the width. For any fixed fraction below 100%, a scan of the kind defined below must sometimes wait longer than that fraction of the input width. This is a paper proof. The elementary part covers every fraction below 50%. The [continuation argument](continuation.md#deadlines-for-scores) extends the strict-drop obstruction past one full width, up to any fixed factor below $3.818841679\ldots$.

## Statements

Use the shortcut map $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. Write $w(n)$ for the length of the ordinary binary expansion of $n>0$.

A **score** $P$ starts in a fixed state of a deterministic machine with finitely many states. It reads the bits of $n$ once, from lowest to highest, stopping at the highest `1`. Each transition adds a fixed real weight. Finally it adds a fixed weight depending on the last state. The total must be bounded below on all positive integers. This includes width, weighted counts of arbitrary fixed patterns and sums of such counts with finite-state corrections. For example, remembering the previous bit lets a machine count overlapping occurrences of `11` in the input.

**Theorem.** For every such score and every fixed $0<c<1$, there are arbitrarily large $n$ for which

$$
P(T^j n)\ge P(n)\qquad (1\le j\le c\,w(n)).
$$

In particular, no score of this form can guarantee even one strict decrease by that deadline on every sufficiently large input. The choice of tick can depend on the whole orbit.

**Corollary for repeated odd ticks.** Write $A_j(n)$ for the number of times $0\le i<j$ with $T^i n\equiv3\pmod4$. For any $0<c<1$ and $\beta>\alpha\ge0$, it is impossible that every sufficiently large $n$ admit some $1\le j\le c\,w(n)$ satisfying

$$
P(T^j n)-P(n)\le \alpha j-\beta A_j(n).
$$

The count checks the two low wires **before** each of the $j$ ticks. It is a count along the orbit. Along an orbit staying above the threshold, a one-tick inequality would bound the upper limiting frequency of these events by $\alpha/\beta$ through summation. The corollary even allows a variable number of ticks between checks.

Neither statement asserts that any fixed positive input escapes. The obstruction concerns a way to prove progress. It leaves open more general scoring mechanisms and arguments restricted to specially chosen orbits.

## The idea

On $2^k x-1$ the first $k$ ticks are odd. Each tick consumes one low `1` and replaces $x$ by $3x$ in this formula. If the machine charges very little for a long run of ones, this already threatens its ability to show a decrease. If it charges heavily, we use a different input. Its low bits look typical to the score, yet a fixed number of ticks converts almost all of them into ones. The construction uses binary expansions of fractions with denominator a power of 3.

The upper bits are chosen at random to prove existence. Their role is to ensure that the extra digits arising from powers of 3 also carry the expected cost. For deadlines strictly below half the input width we can just use two separate pieces of the product. For the longer deadlines we estimate the bits between those pieces as well.

## 1. Costs of random words

Discard unreachable states. Every directed cycle has nonnegative total weight. Otherwise a path to that cycle, many repetitions, and a final `1` would give valid inputs with scores unbounded below. Deleting cycles therefore shows that **every path** has weight at least $-C$ for a machine-dependent constant $C$.

Under the hypothesis that a strict drop always occurs by the deadline, every cycle must have **positive** weight. Indeed, a zero-weight cycle would give a bounded-score sequence of inputs tending to infinity. In any bounded range there are only finitely many scores. A path splits into a simple path and copies of finitely many simple cycles, and the positive cycle weights have a positive minimum if any exist. Consequently some score occurs infinitely often and we can take the least such score. Every smaller score occurs only finitely often, with only finitely many smaller scores possible. Yet all allowed successors satisfy

$$
T^j n\ge n/2^j\ge 2^{(1-c)w(n)-1},
$$

so a strict decrease from that recurrent score on arbitrarily large inputs is impossible. We will use positivity only for the theorem.

A **closed class** is a strongly connected group of states with no outgoing edge to another group. Under independent fair input bits each closed class $F$ has a mean cost $\lambda_F$ per bit. For every starting state in $F$, the average along an $r$-bit random word converges in mean absolute error to $\lambda_F$.

Here is a short justification. Let $M$ be the transition probability matrix on $F$ and $g$ the vector of expected one-step costs. A stationary probability row $\pi$ exists by taking a convergent subsequence of averages of the first $N$ successive state distributions. Every solution to $Mh=h$ is constant, since a maximum propagates to every reachable state. By rank and dimension, the image of $I-M$ is the space of vectors annihilated by $\pi$. Thus, with $\lambda_F=\pi g$, solve

$$
(I-M)h=g-\lambda_F\mathbf 1.
$$

At each step the cost minus $\lambda_F$ plus the change in $h$ has conditional mean zero given all earlier bits. These adjusted costs are bounded and pairwise uncorrelated, so their sum has second moment $O(r)$. The changes in $h$ telescope to a bounded term. This proves the assertion by Cauchy–Schwarz. In particular $\lambda_F\ge0$, and $\lambda_F>0$ if every cycle is positive, by deleting simple cycles and using the minimum cost per bit among them.

Let $Q$ be any nonempty set of states closed under both bits. Starting anywhere in $Q$, a random word reaches some closed class with probability tending to one. There is a fixed positive probability of doing so within a fixed number of steps from each state, so the waiting time has a geometric tail. For an $r$-bit word $v$ in reading order write $G_r(v)$ for the minimum path cost over starting states in $Q$, with no terminal weight. If $\lambda$ is the least mean of a closed class in $Q$, then

$$
2^{-r}\sum_v G_r(v)/r\longrightarrow\lambda.
$$

Indeed, from each start the average cost approaches the mean of the class eventually reached in mean absolute error, by conditioning on the finite entry path and using bounded costs for the tail estimate. Taking the minimum over finitely many starts preserves the lower bound in the limit. Starting in a class of mean $\lambda$ gives the upper bound. For the special case $Q=F$ the **maximum** over starts has the same limit by the same argument.

We will also use a quantitative lower tail for a uniform word of length $L$. For each $e>0$ and each fixed positive integer $d$, the probability that **any** start in $Q$ gives cost below $(\lambda-e)L$ is $O_{e,d}(L^{-d})$. Fix $r$ so the expected minimum cost per bit exceeds $\lambda-e/2$. Split into disjoint $r$-bit pieces, losing at most a constant on a final incomplete piece. The sum of their minimum costs bounds the actual cost from below. For $N$ independent centered bounded variables with a common bound, the $2d$-th moment of their sum is $O_d(N^d)$. Expand the power and discard terms with a singleton index by independence and centering. The remaining terms have at most $d$ distinct indices. Applying Markov's inequality to the $2d$-th power gives the stated tail. Below we only need $d=2$.

## 2. A low word that turns into ones

Following `1` forever from the initial state eventually enters a directed cycle. Write $b$ for its mean weight per bit. In the full proof take $Q$ to be all reachable states. In the elementary alternative take $Q$ to be all states reachable from the cycle of ones, including the cycle. In either case use $\lambda$ from Section 1 for that $Q$ and put $a=\min(b,\lambda)$. Reading $l$ initial ones costs $bl+O(1)$.

For any fixed $e>0$ we construct a rational $y$ of odd denominator and a fixed $D\ge0$ such that $T^D y=-1$. Here parity of a rational of odd denominator is parity of its numerator. Its first $k$ binary digits mean the residue $u_k=y\bmod 2^k$ in $[0,2^k)$, obtained by inverting the denominator modulo $2^k$. We read all $k$ digits, including any high zeros. We arrange that their cost is at most $(a+e)k+O(1)$.

If $b\le\lambda$, take $y=-1$ and $D=0$. Otherwise choose a finite low-bit word that takes the machine from its initial state to a closed class $F$ of mean $\lambda$. Record the corresponding parity word of length $d$ by iterating $T$ on a representative. Each tick loses at most one digit of congruence precision. Conversely the first $d$ parities determine the low $d$ bits, since the inverse branches are $v\mapsto 2v$ and $v\mapsto(2v-1)/3$ and both multiply differences by 2 times an odd-denominator unit.

For a positive integer $r$ let

$$
z_r=-1-(2/3)^r.
$$

Then $T^r z_r=-2$ and $T^{r+1}z_r=-1$. Apply the inverse branches of the recorded parity word in reverse order to $z_r$, obtaining $y$. Thus $D=d+r+1$ and the low word forces entry into $F$. The reduced denominator is $3^R$ where $R$ is $r$ plus the number of odd inverse branches. Each odd inverse increases the exponent by one and an even inverse preserves it.

For example, $z_2=-13/9$ has low eight bits `00011011` because $9\cdot27\equiv-13\pmod{256}$. The ordinary orbit begins $27\to41\to62\to31$. The result is five low ones, as required.

To see why $r$ can make the cost small, write $y=A/3^R$ in lowest terms. After stripping $i$ low bits the remaining rational is

$$
\frac{y-u_i}{2^i}=-\frac{m_i}{3^R}.
$$

The positive integers $m_i=(3^Ru_i-A)/2^i$ are prime to 3. Since $0\le u_i<2^i$, they are below $3^R+|A|/2^i$ and hence strictly below $3^R$ for all sufficiently large $i$, using coprimality. They satisfy $m_{i+1}\equiv m_i/2\pmod{3^R}$ and visit every invertible residue modulo $3^R$ in one period. Indeed 2 has order $2\cdot3^{R-1}$, since $4-1$ is divisible by 3 exactly once and each cubing adds exactly one factor of 3 to the difference from 1 by the binomial expansion. Together with the order 2 modulo 3 this proves the claim by induction.

Consequently for each **fixed** length $L$, the overlapping $L$-bit pieces of this tail become uniformly distributed as $R\to\infty$. Each piece is $-m_i/3^R\bmod 2^L$. In the interval $[1,3^R)$ the integers prime to 3 occupy each class modulo $2^L$ with asymptotically equal frequency, by grouping them into intervals of length $3\cdot2^L$.

Choose $L$ large enough that the uniform average of the maximum $L$-bit cost in $F$, divided by $L$, is at most $\lambda+e/2$. Then choose $r$ large enough that averaging this same quantity over the period costs at most $\lambda+e$ per bit. To pass from overlapping pieces to the actual run, sum the costs of all length-$L$ pieces within the first $k$ bits after entry. Every interior transition is counted $L$ times. The two boundary errors are bounded for fixed $L$, and each piece costs at most its maximum over $F$. The periodic average incurs only a bounded error for fixed $r$. This proves the required estimate with $y$ and $D$ now fixed independently of $k$.

## 3. The same orbit at every possible stopping time

Choose $x$ uniformly from $0,\ldots,2^\ell-1$ and set $n=2^k x+u_k$. We will only need choices with $x>0$. Write $s$ for the number of odd ticks before $D$ on $y$. For $D\le j<k$,

$$
\begin{aligned}
T^j n &=2^{k-j}(q_j+1)-1,\\
q_j&=3^{M_j}x+B_j,\qquad M_j=j-D+s,\\
B_j&=3^{j-D}C_k-1,\qquad C_k=3^s(u_k-y)/2^k.
\end{aligned}
$$

Indeed, $n$ and $y$ have identical first $k$ parity bits. Each tick halves their difference and each odd tick also triples it. After $D$ ticks the reference value is $-1$ forever. The denominator of $y$ divides $3^s$ by the construction, so $C_k$ is a positive integer bounded independently of $k$. Thus $B_j\ge0$ and $B_j=O(3^{M_j})$.

The binary word of $T^j n$ has $k-j$ low ones followed by the bits of $q_j$. In particular almost every tick under consideration registers `11`. Fix $0<\eta<\rho<1$ and consider **all** integers $j$ in the interval

$$
\eta k\le j\le\rho k.
$$

For large $k$ the state after the low ones belongs to $Q$ in both versions of the proof.

Suppose that every large input admits a strict drop within the deadline, or that every large input admits the event-count inequality within the deadline. In either case chain such choices until the cumulative time $j$ first reaches $\eta k$. All inputs where we make a choice tend to infinity with $k$, since $n\ge2^k$ and each tick at worst halves the input. A tick adds at most one bit, so at the first crossing

$$
j\le \eta k+c(k+\ell+\eta k).
$$

We will choose parameters to make this at most $\rho k$. For the theorem, chaining gives $P(T^j n)<P(n)$. For the corollary the event counts add, and $A_j(n)\ge j-D$, so

$$
P(T^j n)-P(n)\le-(\beta-\alpha)\eta k+\beta D.
$$

It suffices to contradict the corresponding comparison **simultaneously** throughout the interval. No assumption about the rule used to choose the stopping times is needed.

## 4. Elementary proof for $c<1/2$

Set $\ell=k$ and choose $\eta>0$ small enough that $\eta+c(2+\eta)<\rho<1$. Use $Q$ reachable from the cycle of ones.

With probability bounded away from zero the initial score satisfies

$$
P(n)\le (a+\lambda+2e)k+O(1).
$$

To see this, if the low word already entered $F$, the random upper word has mean cost per bit approaching $\lambda$ in mean absolute error. If the low word is all ones, from each state of its eventual cycle there is a bounded-length word entering a class of mean $\lambda$. Requiring that word at the start of the random bits costs a fixed positive probability. In either case also require the top bit to be one, which fixes one more bit and changes the estimate by at most a bounded cost. Section 2 supplies the low-word bound.

Write $L_3=\log_2 3$. Pad $q_j$ with high zeros to length

$$
N_j=k+\lceil M_j L_3\rceil+C_0
$$

for a sufficiently large fixed integer $C_0$. The bottom $k$ bits are exactly uniform since the stride $3^{M_j}$ is odd. The top

$$
t_j=\min(k,\lfloor M_j L_3\rfloor)
$$

bits have probability $O(2^{-t_j})$ for each specified word. Indeed an interval of length $2^{N_j-t_j}$ contains at most $1+2^{N_j-t_j}/3^{M_j}$ points of this progression. These two pieces are disjoint. There is no need for independence between them.

Both lengths are proportional to $k$. Section 1 gives failure probability $O_e(k^{-2})$ per piece for the lower bound of $\lambda-e$ per bit, including all possible starting states in $Q$. Summing over $O(k)$ choices of $j$ gives probability tending to zero. On the additional event that the high bit of $x$ is one, there are only $O(1)$ padding bits to remove. The untested middle piece costs at least $-C$. We obtain simultaneously

$$
P(T^j n)\ge a(k-j)+(\lambda-e)(k+t_j)-O(1).
$$

Intersect the high probability event with the positive probability initial bound. Then throughout the interval

$$
P(T^j n)-P(n)\ge \lambda(t_j-j)-4ek-O(1)
$$

because $a\le\lambda$. Here $t_j-j\ge\min((L_3-1)\eta,1-\rho)k-O(1)$. For the strict-drop hypothesis $\lambda>0$, so sufficiently small fixed $e$ gives a positive difference. For the event-count hypothesis use $\lambda\ge0$ and choose $4e<(\beta-\alpha)\eta$. Both contradict Section 3. This finishes the elementary proof.

## 5. Reading the intervening bits

For the full result we use the [same number-theoretic estimate as in the balanced-record argument](../paper/balanced-record.tex). We give the details to specify its range.

### Window lemma

Let $\ell=\lfloor\delta k\rfloor$ for fixed $\delta>0$, and $v=\lfloor\epsilon k\rfloor$ for fixed $0<4\epsilon<\delta$. Let $x$ be uniform on $[0,2^\ell)$ in the integers. Suppose $q=3^M x+B$ with $0\le M=O(k)$ an integer and $B$ a fixed nonnegative integer independent of $x$, allowed to vary with $k,M$. For a window of $v$ bits ending just before bit $p$ with

$$
v\le p\le M L_3+\ell-3\epsilon k,
$$

the probability of any specified word is $O(2^{-v})$, uniformly in the indicated parameters for sufficiently large $k$. The window is $\lfloor q/2^{p-v}\rfloor\bmod 2^v$.

For $p\le\ell$ the distribution is exactly uniform. Otherwise we claim that for $1\le h<2^v$,

$$
\left\|h3^M/2^p\right\|>2^{-\ell+2\epsilon k},
$$

where the norm measures distance to the nearest integer. On a violation put $U=h3^M$ and $V=2^p$ times the nearest integer. The upper bound on $p$ gives $U/2^p\ge2^{-\ell+3\epsilon k}$, so $V$ cannot be zero. Equality $U=V$ is impossible since $h<2^p$.

We use [Schlickewei's Subspace Theorem, Theorem 1.1 in Evertse's notes](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf), in the form also stated in [the zero-tail argument](../paper/zero-tail-growth.tex). In dimension two use the independent forms $U,U-V$ at the real place and $U,V$ at both 2 and 3. Here $|m|_p=p^{-\nu_p(m)}$ for a nonzero integer $m$, where $\nu_p(m)$ counts factors of the prime $p$. The product of absolute values is at most

$$
h\,|U-V|/2^p\le 2^{v-\ell+2\epsilon k}.
$$

This is exponentially small while the maximum coordinate is at most $2^{O(k)}$. Dividing by a common factor $d$ only decreases the product, by a factor $(d|d|_2|d|_3)^2\ge1$. The theorem puts any infinite sequence of violations with $k\to\infty$ on finitely many rational lines. On each such line $U/V$ is fixed. Yet $|U-V|/|V|\le2^{-\ell+2\epsilon k}$ tends to zero, contradicting $U\ne V$.

To convert this spacing estimate to a probability bound, put $H=2^v$. A tested word is an interval of length $1/H$ for the fractional part of $q/2^p$. At every frequency $0<|h|<H$ the magnitude of the average of $\exp(2\pi i h q/2^p)$ is $O(2^{-2\epsilon k})$ by summing a geometric series and applying the spacing estimate. Center the nonnegative Fejér kernel

$$
K_H(t)=H^{-1}\left|\sum_{m=0}^{H-1}\exp(2\pi i m t)\right|^2
$$

at the interval midpoint. On $|t|\le1/(2H)$ the sine formula for the sum gives $K_H(t)\ge4H/\pi^2$. Its constant coefficient is one and its other coefficients have magnitude at most one and frequencies below $H$ in absolute value. Thus the expected kernel value is $1+O(H2^{-2\epsilon k})=O(1)$. The probability bound follows.

## 6. Full proof for $c<1$

Take $Q$ to be all reachable states and $\lambda$ the least mean of any reachable closed class. Choose $\eta>0$ so small that $\eta+c(1+\eta)<1$. Then take $\delta>0$ sufficiently small that $\eta+c(1+\delta+\eta)<\rho<1$ for a fixed $\rho$. Use $\ell=\lfloor\delta k\rfloor$ and the low word of Section 2.

Let $W$ bound the absolute value of each transition weight. For every $x$ with top bit one,

$$
P(n)\le (a+e)k+W\ell+O(1).
$$

For each $j$ in Section 3, take consecutive disjoint windows of width $v$ starting at the low end of $q_j$, stopping before the upper limit in the window lemma. There are $O_\epsilon(1)$ windows per $j$, and the total length tested is at least $M_j L_3+\ell-4\epsilon k$. On the event that $x$ has top bit one, all these bits are within the actual word, since $q_j\ge3^{M_j}2^{\ell-1}$. In applying the probability estimate we first use the entire uniform sample space.

The window lemma and the lower tail in Section 1 give failure probability $O_{e,\epsilon}(k^{-2})$ per window for the $\lambda-e$ lower bound per bit from every possible starting state. The sum over all windows and all $j$ tends to zero. Thus there exists $x$ with top bit one and all those bounds. The untested high part costs at least $-C$. The number of tested bits is at most $(L_3+\delta)k$, since $M_j\le j<k$. It follows that simultaneously

$$
\begin{aligned}
P(T^j n)&\ge a(k-j)+\lambda(M_jL_3+\ell-4\epsilon k)-e(L_3+\delta)k-O(1),\\
P(T^j n)-P(n)&\ge\lambda(L_3-1)\eta k
-\big[W\delta+4\lambda\epsilon+(1+L_3+\delta)e\big]k-O(1).
\end{aligned}
$$

In the last line we used $M_j=j-O(1)$ and $a\le\lambda$. Under the strict-drop hypothesis $\lambda>0$. Choose $\delta$, then $\epsilon$ with $4\epsilon<\delta$, then $e$ small enough that the bracket is below $\lambda(L_3-1)\eta$. Under the event-count hypothesis $\lambda\ge0$ suffices. Choose the bracket below $(\beta-\alpha)\eta$. The initial choices of $\eta$ and $\rho$ allow these reductions. As $k$ tends to infinity each case contradicts its comparison in Section 3. This proves both claims.

The argument gives no effective first failing input for the longer deadlines. Its randomness is only a device for finding a finite word. All candidate stopping times in the contradiction concern that same word and its own forward orbit.
