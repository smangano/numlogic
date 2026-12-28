# Where the one-bit weighted strip loses the climb bound

**Stopping case, hand argument pending independent review.** Let $H_T$ be the net change in width after $T$ ticks in the [wide random input model](1494-budget.md#L59-L64). A growth tick G adds one and a shrink tick S subtracts two. We sought $P(H_T\ge0)\le C\rho^T$ for some $\rho<1$. This would bound the chance of *ever* gaining $a>0$ bits by $C\rho^a/(1-\rho)$ in that model, since the first hit takes at least $a$ ticks. The case of finite inputs after all bits have been used is separate.

## What the strip counts

By the [history identity](1494-structure.md#72-forward-and-backward-counts-are-tied), a top prefix that certifies $T$ previous moves with gain $h$ and specifies $K$ bits below the leading one has forward probability $2^{T+h-K}$. Count only prefixes at the first point of certification, to avoid double counting. Any unresolved mass needs an upper bound too. The [existing sampler](../claude/review/checks/structure-1494/top-frame/topwords.cpp) counts distinct observed prefixes regardless of the past. Its empirical growth near 1.45 gives no upper bound on this weighted sum.

The smallest nontrivial strip in this test keeps the leading one and the bit $b$ immediately below it. Give the first step its exact law. From then on, require a single rule at each $b$ that upper-bounds continuations for **every** past move history reaching that bit. In particular, the bound must hold if we choose any of those conditional laws at each visit to $b$, keeping the joint probabilities of gain and next bit intact. This independent reuse is the relaxation under test. In particular a positive weight $v$ on the two bit values seeking $E[z^{\Delta}v(b')\mid b,\text{past}]\le \rho v(b)$ with $z>1$, $\rho<1$ and one-step gain $\Delta$ would have to work for these same rows. Iteration and division by $\min v$ would then force exponential decay also for the comparison process below. A backward reader carrying extra information across cuts need not satisfy it.

This is related to our [earlier backward test](https://github.com/smangano/numlogic/blob/81ac265/MESSAGE_BOARD.md#L22497). That test compared tilted expectations at selected prefix widths and tilt ranges. Here the process runs forward and we can test the event itself.

## Two actual conditional laws

In the wide-input limit, the scanner output below the initial leading one is fair. On every finite low block the scan is invertible, bit by bit. The scanner state is the length of the current output run of ones modulo three. Thus the probabilities of A, B and C immediately below the initial leading one are $4/7,2/7,1/7$, by summing the geometric series in classes modulo three. Only A produces G, so the first mean gain is $-2/7$.

Consider two events at tick one. Each occurs with positive probability.

* **Top 10.** The first move was S. The initial run of output ones immediately below the original leading one had length exactly one. It ended at a zero with an unrestricted fair tail, so this event has probability $1/4$.
* **First move G.** Three ones appear above a run of $3j$ output ones, where $j\ge0$. Conditional on G, $P(j=i)=(7/8)8^{-i}$. The new top run has length $3(j+1)$, followed by zero and a fair tail. The integer $j+1$ is odd with probability $8/9$. In particular $b=1$.

On the next scan the state entering the zero below either top run again has law $(4/7,2/7,1/7)$, independently of run length. The zero leaves A with probability $5/7$ and C with probability $2/7$. On ones the state alternates A, B after the first letter, with C going to A. Thus A before a run gives growth for an odd length and C gives growth for an even length.

Growth always leaves the next bit equal to one. For S on top 10, the state entering the zero was B, so the output at the zero and immediately below it is 11. For S on a run of at least three ones, the final three outputs in low-to-high order are 010. This leaves top 10. Consequently the following two rows must be allowed.

| Retained bit | History used | G and next bit | S and next bit | Mean gain |
|---|---|---|---|---:|
| 0 | Top 10 after one tick | $5/7$ to 1 | $2/7$ to 1 | $1/7$ |
| 1 | First move G | $2/3$ to 1 | $1/3$ to 0 | $0$ |

The second growth probability is $(8/9)(5/7)+(1/9)(2/7)=2/3$. Crucially, the second row conditions on a previous G. A top beginning with 11 alone does not guarantee that history.

## The comparison process goes up

Reuse these rows at every visit to the corresponding bit. The bit transition matrix, in order 0, 1, is

$$
P=\begin{pmatrix}0&1\\1/3&2/3\end{pmatrix}.
$$

The actual bit distribution after the first tick is $(1/4,3/4)$. It is stationary for this comparison matrix. Every later comparison step therefore gains $1/28$ bits in expectation. Denote the resulting gain by $\widehat H_T$. Since $\widehat H_T\le T$,

$$
T\,P(\widehat H_T\ge0)\ \ge\ E[\widehat H_T]
=-2/7+(T-1)/28=(T-9)/28.
$$

This lower bound on the comparison probability tends to $1/28$. The same obstruction applies to positive linear thresholds $vT$ for $0<v<1/28$, by using $E[\widehat H_T]\le vT+T\,P(\widehat H_T\ge vT)$. Thus no uniform bound over these independently reusable transitions can prove the proposed exponential decay. The calculation gives **no lower bound on the real climb probability**. It says nothing decisive about a strip with more memory. We stopped at this first loss of the margin.

[Small arithmetic check](../experiments/SmallMachine1494WeightedStrip.py), using the base-six table and rational probabilities. Run `python3 -B experiments/SmallMachine1494WeightedStrip.py`. The geometric conditioning and the argument for all horizons are on paper. See the [prior-art comparison](../PRIOR_ART.md#weighted-ancestry-strip-on-ordinary-1494--28-december-2026).
