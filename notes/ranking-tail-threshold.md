# Why the shared low bits matter

*17 December 2026. [Reader upper bounds](../paper/heads434/TailReject.lean) · [Counterexample relation](../paper/heads434/TailCounter.lean) · [Transition table and tests](../paper/check-tail-counter.py)*

A finite reader looks at two binary words starting with their least significant bits. Its answer $R(x,y)$ means that $y$ ranks strictly below $x$. We require a transitive, well-founded comparison. Write $P1^a$ for a word starting with the low bits $P$ and ending with $a$ high ones. Let $L_Q$ be the least common multiple of $1,\ldots,Q$.

Suppose $e>0$ is divisible by $L_Q$. How long must the run of ones be before **every** such reader with at most $Q$ states rejects the ordered pair $(P1^a,P1^{a+e})$?

| Shared low bits | Sufficient condition for rejection | What limits improvement |
|---|---|---|
| $P$ empty | $a\ge Q$ | The reader starts inside both runs of ones. |
| $P$ arbitrary | $a\ge 2Q^2$ | A reader with $4n+6$ states accepts an example at $a=n(n+1)$. |

The quadratic dependence in the second row is necessary up to a constant factor. This result concerns arbitrary binary pairs. It leaves open how much time a family of rankings can cover on actual [Collatz orbits](ranking-depth.md).

## Where the proof splits

[Lean proves](../paper/heads434/TailReject.lean) the following restriction in `few_ones_left`. Suppose $a\ge q$ and a $q$-state reader accepts such a pair. At any point of the accepting computation where only ones remain on both tapes, **fewer than $q$ digits can remain on the first tape**. Otherwise a repeated state allows extensions that contradict transitivity and well-foundedness.

With two all-ones words we can apply this immediately, before reading any digit. This is `rejects_unary`. With a shared low word, the first head may have read almost its entire input while the second head is still finishing $P$. The [general upper bound](../paper/heads434/TailPeriod.lean) then uses a quadratic threshold to shorten the remaining path.

## A comparison that exploits this delay

Fix $n\ge1$. Set $a=n(n+1)$, let $W=1^n0$, and define

$$
A=\{x:x\text{ has exactly }n\text{ zeros}\},\qquad
B=\{1+c(n+1)+d(n+2): c,d\in\mathbb N\}.
$$

Here $\mathbb N$ includes zero. The important fact is that $B$ skips $a$ but contains $a+e$ for every positive multiple $e$ of $n+1$. This is an instance of the classical [two-generator Frobenius problem](https://cs.uwaterloo.ca/~shallit/Talks/frob225.pdf#page=9). There is a short direct check.

* If $a=1+c(n+1)+d(n+2)$, reducing modulo $n+1$ forces $d\ge n$. That makes the right side too large.
* For $e=m(n+1)$ and $m\ge1$, we have $a+e=1+(m-1)(n+1)+n(n+2)$.

Write $t(x)$ for the length of the final run of ones in reading order. The reader accepts only if $x\in A$. It then needs one of the following conditions.

1. $y\notin A$.
2. $y=W^r1^b$ for some $r\ge0$ and $b\in B$, and $t(x)=r(n+1)$.

Why is this a legitimate ranking? Every edge between members of $A$ forces $r=n$, so $t(x)=a$ and $t(y)\ne a$. No two such edges can occur consecutively. All other edges lead outside $A$, where there are no outgoing edges. Every two-edge path has its direct shortcut by condition 1. The comparison is transitive, and its longest chains have at most two edges.

Now take $P=W^n$. Both $P1^a$ and $P1^{a+e}$ belong to $A$. Condition 2 accepts this pair for $e=L_{4n+6}$, since $n+1$ divides that number. For example, at $n=2$ we have $P=110110$ and $a=6$. The allowed lengths $1+3c+4d$ skip 6 and include 9. A gap of 3 illustrates the test. The fully aligned gap at 14 states is 360,360.

## How to implement it in $4n+6$ states

Both heads start at the low end. Each transition must read at least one digit. Acceptance requires consuming both words completely. All inputs are canonical spellings of positive numbers.

| States | Count | Moves |
|---|---:|---|
| $C_0,\ldots,C_{n-1}$ | $n$ | Read only $x$. Count zeros, ignoring ones. On zero number $n$, choose either $A_0$ or $U_0$. |
| $A_0$ | 1 | Read any remaining ones of $x$ alone. Read the first digit of $y$ alone and go to $D_0$ on one or $D_1$ on zero. |
| $D_0,\ldots,D_{n+1}$ | $n+2$ | Read only $y$, counting zeros up to $n+1$. All these states except $D_n$ accept. |
| $U_0,\ldots,U_n$ | $n+1$ | Read one on $x$ for every symbol of each $W$ block on $y$, returning to $U_0$ at the block boundary. From $U_0$ one may instead read a single one on $y$ alone and enter $E_0$. |
| $E_0,\ldots,E_{n+1}$ | $n+2$ | Read only ones on $y$. Advance around a cycle of length $n+2$, with an optional return from $E_n$ to $E_0$ for a cycle of length $n+1$. Only $E_0$ accepts in this group. |

The initial state is $C_0$. Unlisted moves are forbidden. After leaving the $C$ states, any further zero on $x$ makes complete consumption impossible. The $D$ branch checks condition 1. On the $U$ branch a successful switch to $E_0$ must occur exactly when $x$ ends. Thus $t(x)$ equals the number of complete blocks read on $y$ times $n+1$. The remaining requirement is exactly membership in $B$. Conversely the data witnessing either condition specify an accepting computation.

On the example pair, the first head finishes **all** of its high ones while the second reads $P$. The second tape still has $a+e$ ones left. This is precisely the case the linear proof cannot reach.

For a budget $Q\ge10$ take $n=\lfloor(Q-6)/4\rfloor$ and $e=L_Q$. The reader fits the budget and accepts at $a=n(n+1)$, with $a/Q^2\to1/16$. Consequently no uniform subquadratic threshold works for arbitrary $P$.

## What was checked

[Lean](../paper/heads434/TailCounter.lean) checks the arithmetic, strict decrease of a score taking values 0, 1 and 2, transitivity, well-foundedness, and the accepted pairs for the defined relation. The equivalence between the transition table and that relation, and the state count, are hand proofs. The [Python checker](../paper/check-tail-counter.py) tests the implementation on all 260,100 ordered pairs of positive inputs through eight bits across $n=1,\ldots,4$, plus selected longer words through $n=10$. For the large least-common-multiple gaps it checks cycle counts directly.

```sh
python3 paper/check-head-transfer.py --finite-cover
python3 -B paper/check-tail-counter.py
```

The arithmetic of two cycle lengths is classical. See also [To on unary automata and arithmetic progressions](https://arxiv.org/abs/0812.1291). The key feature here is how the two heads verify a quadratic length while the ranking still has chains of at most two edges. We make no priority claim.

## Extension to actual Collatz orbits

**Update.** [A second construction](ranking-orbit-threshold.md) now realizes the quadratic obstruction on actual orbits. It puts a marker before the blocks and uses a reader with $9n+22$ states. Its equivalence and size bound are verified in Lean. The discussion below explains why the original example needed modification.

The [orbit construction](../paper/heads434/SyncWitness.lean) produces special shared words. In fact, its seed is $2^s u-1$ with $3^s>2^{s+2e}$, hence $s>2e$. Its low end starts with at least $s$ ones. The specific word $W^n$ above starts with just $n$ ones before the first zero. The example therefore does not directly realize those orbit pairs.

A long initial run alone is easy to accommodate. Add two states that independently skip an initial run of ones and its first zero on each tape, then run the same comparison on the remaining words. This preserves transitivity and well-foundedness by applying the same partial function to each input. It accepts examples with an arbitrarily long common initial run, with the gap chosen for the enlarged state budget. A better upper bound via this route would have to exploit more of the arithmetic of the shared word.
