# What a sublinear recurrence bound would prove

Let $L(n)$ denote the **least** order of a homogeneous rational recurrence valid on the first $n$ terms of $b$. Coefficients can vary with $n$. For each seed of either map [Lean proves the equivalence](../lean/CollatzOrderDichotomy.lean)

$$
 L(n)=o(n)
 \quad\Longleftrightarrow\quad 2L(n)\le n\ \text{eventually}
 \quad\Longleftrightarrow\quad L(n)\ \text{is bounded}
 \quad\Longleftrightarrow\quad \exists i<j,\ y_i=y_j.
$$

The [Berlekamp–Massey jump rule](https://crypto.stanford.edu/~mironov/cs359/massey.pdf#page=3) gives $L(n)+L(n+1)=n+1$ whenever the order increases. Thus an eventual half-length bound freezes the order. The earlier endpoint estimate then bounds the orbit, forcing a repeat. Conversely, a repeat gives $z_i b_{k+j}=z_j b_{k+i}$ for every $k\ge0$. This rules out divergence if proved for every input, while permitting cycles other than $1,2$.

**A single prefix can suffice for ordinary Collatz.** For $x<2^w$, [Lean proves](../lean/CollatzOrderBounds.lean) that an order-$r$ recurrence matching $n$ terms predicts the entire sequence with its original coefficients whenever

$$
 n\ge\max\{(r+1)^2,\ 16r+3+w\}.
$$

The extra coordinate $z$ obeys $z_{i+1}=6z_i-4b_i$. The Boolean condition $b_i(b_i-z_i)=0$ is linear in the pairwise products of the $r+1$ register coordinates. The quadratic length guarantees that this constraint continues forever. The second threshold uses the finite seed to recover every later bit of the actual orbit.

For $n\ge2(515+w)$ every ordinary Collatz seed satisfies $L(n)\le n+1-\sqrt n$. A nonrepeating orbit also satisfies $L(n)>\sqrt n-1$. The upper bound remains linear. For either map, on a nonrepeating orbit, $\liminf L(n)/n=0$ is equivalent to $\limsup L(n)/n=1$. Sublinear order on a subsequence with bounded ratios of successive lengths would already force a repeat.

**Exact checks.** If the orbit first enters $\{1,2\}$ at time $t$, [Lean proves](../lean/CollatzRepeatOrder.lean) $L(n)=t+2$ for every $n\ge2t+3$. For [seed 27](../lean/CollatzOrderExamples.lean) this gives 71 from length 141 on $T$ and 49 from length 97 on $G$. Run [the exact rational checks](../experiments/CollatzOrderChecks.py) with `python3 -B experiments/CollatzOrderChecks.py`. The script also builds a family of finite words that delay the first failure of the Boolean test for quadratically many clocks in the register size. The seed changes with the word. See pages 8–10 of the [note](../output/pdf/zero-tail-growth.pdf) for the proofs and the distinction between finite examples and a fixed input.
