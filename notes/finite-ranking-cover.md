# Why a fixed finite collection of rankings misses Collatz pairs

*17 December 2026. [Main Lean statements](../paper/heads434/FiniteCover.lean) · [Verification](#verification) · [Earlier fixed-horizon result](independent-heads.md)*

Suppose we have two rules for saying that a later value on a Collatz orbit ranks below an earlier one. For each pair of times, we can use **either** rule. Can we cover every pair on every orbit?

**No**, if each rule compares ordinary binary numerals with a one-way finite-state machine and its strict comparison is transitive and well-founded. Even an arbitrary fixed finite collection fails. The point is to get *one pair that all of them miss at once*.

## What is being ruled out?

Use the shortcut map $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. A comparison $R(x,y)$ says that $y$ ranks strictly below $x$. It may leave some pairs incomparable. We assume three things.

* **Transitivity.** From $R(x,y)$ and $R(y,z)$ we can infer $R(x,z)$.
* **Well-foundedness.** There is no infinite chain $R(x_0,x_1),R(x_1,x_2),\ldots$ on positive integers.
* **Rationality.** A finite-state reader accepts exactly the pairs in $R$. It reads both canonical binary words low bit first. At each move it consumes one bit from either tape or both, with no bound on the distance between the heads. It may guess its moves. An accepting run has to finish both tapes. “Rational” describes the relation recognized by this device. The ranks need not be fractions or even numbers.

[Podelski and Rybalchenko's transition-invariant theorem](https://swt.informatik.uni-freiburg.de/berit/papers/transition-invariants.pdf) explains why coverage of **all** forward pairs would suffice for termination. Given an infinite run, color each pair of times by one relation covering it. Infinite Ramsey gives an infinite subsequence on which a single color covers all pairs, contradicting well-foundedness. Their general theorem allows nontransitive components. Our independent-head obstruction uses transitivity of each component. For [synchronous readers](../paper/heads434/SyncCover.lean), which process aligned columns with padding, Lean also proves the obstruction without transitivity.

There is a real distinction between the following two experiments.

| What stays fixed? | What can happen? |
|---|---|
| Fix a finite horizon $r$ before designing the rankings. | [Two opposite orders on a finite coloring](independent-heads.md#what-two-ranks-can-cover) suffice for every **distinct** forward pair through $r$. This is a hand proof. |
| Fix the rankings before choosing the depth. | At arbitrarily late depths, a single distinct pair defeats the whole family. This is proved in Lean. |

The [depth bounds](ranking-depth.md) quantify the difference in states and prove that the common high run need only have quadratic length.

## How often do failures occur?

[`misses_budget`](../paper/heads434/FiniteCover.lean) lets us fix just a state budget $Q$ and a positive sampling stride $k$. There is a finite $W$ such that, for **every** $N\ge0$, some multiple $t$ of $k$ in $(N,N+W]$ has the following property. For every cutoff $B$ there exists $x$ with

$$
T^i(x)>B\quad(0\le i\le t),\qquad
T^t(x)>2^{\lfloor t/5\rfloor}x,
$$

and **every** eligible comparison with at most $Q$ states rejects $(x,T^t(x))$. Even choosing a reader after seeing the pair cannot help within that budget. Take the largest reader in a finite collection to obtain [`finite_misses`](../paper/heads434/FiniteCover.lean), or see [`two_misses`](../paper/heads434/FiniteCover.lean) for two.

The interval bound $W$ is uniform in $N$ and $B$, and could be enormous. A chosen depth works for arbitrarily large seeds. Different depths may use different seeds. This gives a frequency statement about **depths**, with no claim about the density of **seeds**. It does not show that any one orbit diverges, or that all intermediate pairs on a segment fail.

## See it in nine steps

The shortcut orbit begins

$$
937\to1406\to703\to1055\to1583\to2375\to3563\to5345\to8018\to4009.
$$

Here are the endpoints in conventional binary, high bit first.

```text
 937      1110101001
4009    111110101001
        ^^
```

All ten low bits are unchanged. The endpoint gained two high ones. In reading order this is $P1^3$ followed later by $P1^5$, with $P=1001010$.

This pair defeats all **two-state** transitive well-founded readers. Two states and two rankings are different restrictions. The general theorem for two rankings allows arbitrarily many states in each.

The example uses a small extra calculation. The general Lean argument below asks for $2q^2=8$ common high ones when $q=2$. It needs that many only in the case where fewer than two first-tape symbols remain. [This Python check](../paper/check-leading-ones.py) verifies that three suffice here. It checks all 16 possible relations on two states for moves reading just an output one. With one input one left, it also checks each possible edge reading that one, with or without a simultaneous output one. In all 128 cases, every path on five output ones can be replaced by one on three with the same endpoints. The rest follows from the general proof. The numerical example is separate from the Lean theorem.

## Making the two endpoints agree on every low bit

The orbit construction in [SyncWitness.lean](../paper/heads434/SyncWitness.lean) has two controls. We can ask for any number $a\ge1$ of common high ones and any positive divisor $D$ of the number of added ones. We can also require $D$ to divide the elapsed time.

Choose $s,e>0$ so that $D$ divides both, and

$$
1<\rho=\frac{3^s}{2^{s+2e}}<1+\frac{1}{4\cdot2^a}.
$$

Put $K=3^s-2^{s+e}$. This is positive and odd, so arbitrarily large $L$ satisfy $2^L\equiv1\pmod K$. Define

$$
z=\frac{(2^e-1)(2^L-1)}{K},\qquad x=2^s z-1,\qquad w=L-e.
$$

The first $s$ ticks are odd, reaching $3^s z-1$. The defining equation for $z$ gives the exact identity

$$
3^s z-1=2^e\left(x+(2^e-1)2^w\right).
$$

The next $e$ ticks are even. Thus the endpoint $y$ equals $x+(2^e-1)2^w$. For large enough $L$, the number $x$ has exactly $w$ bits and begins with at least $a$ ones. Indeed

$$
\frac{x}{2^w}\;\longrightarrow\;
\frac{2^e-1}{2^e\rho-1}\quad\text{in }(1-2^{-a},1).
$$

So $y$ consists of $e$ new high ones followed by the entire spelling of $x$. We can make all intermediate values exceed any fixed cutoff by increasing $L$. Lean uses integer inequalities throughout, including in place of this limit.

**Why exponential growth on these segments?** If $s\ge4e$, then $\rho\ge(81/64)^e$, too large for the chosen interval. Hence $t=s+e<5e$. The added $e$ bits already imply $y>2^{\lfloor t/5\rfloor}x$.

**Why bounded gaps in time?** The [binary prefix lemma](../lean/CollatzPowerPrefixes.lean) supplies exponents $m$ with bounded gaps for which $3^m/2^d$ is just above 1, where $d=\lfloor m\log_2 3\rfloor$. Ask for enough initial zeros after the first one that raising this ratio to the power $2D$ keeps it in the desired interval. Set $s=2Dm$ and $e=D(d-m)$. Then $t=D(m+d)=D\lfloor m\log_2 6\rfloor$. Increasing $m$ by one increases this last expression by at most $3D$. The bounded gaps carry over.

## Why every reader misses the same pair

Here is the reader lemma, independent of Collatz. Fix $q\ge1$. Let $P$ be **any** binary word, $a\ge 2q^2$, and $e>0$ divisible by every integer from 1 to $q$. Then a transitive well-founded $q$-state comparison cannot accept

$$
(P1^a,\;P1^{a+e})
$$

in low-first order. The formal statement is [Tail.rejects_quadratic](../paper/heads434/TailReject.lean). For all readers with at most $Q$ states at stride $k$, the orbit construction uses $a=1+2Q^2$ and $D=kQ!$.

### First locate both heads

[Cut an accepting path](../paper/heads434/TailCut.lean) the instant both heads have passed their copies of $P$. At least one run of ones is still untouched.

If fewer than $q$ ones remain on the first tape, all $a+e$ remain on the second. We can [shorten the second run](../paper/heads434/TailPeriod.lean) to $a$, accepting a self-comparison. Divide the output into blocks of $q$ bits. Each block that consumes any input uses up at least one of the fewer than $q$ input bits. Reserve the first block consuming no input. It contains a loop of length $1\le d\le q$.

While the output is still longer than $a\ge2q^2$, there are at least $2q$ full blocks. At least $q$ further blocks consume no input. Each provides a loop that can be removed independently. Among the first $d$ such loop lengths, two of the $d+1$ partial sums agree modulo $d$. Remove the intervening loops. Repeat on the shortened path, leaving the reserved block intact. Once the total is at most $a$, the length agrees with $a$ modulo $d$ since $d\mid e$. Pump the reserved loop to restore the length to exactly $a$.

Otherwise at least $q$ input ones remain. Sample a state at each of $q+1$ successive input positions. [Repeating the loop](../paper/heads434/TailPump.lean) between two equal states gives, for all $j\ge0$,

$$
S(uj,e+vj),\qquad 1\le u\le q,\quad v\ge0,
$$

where $S(i,j)$ means the reader accepts $(P1^{a+i},P1^{a+j})$. The second head might travel arbitrarily far while the first consumes $u$ bits.

### Turning the loop into a contradiction

If $u>v$, take $j=e/(u-v)$ and get a self-comparison. If $u=v$, iterate on multiples of $u$ to obtain an infinite descent. The case $v>u$ is harder. Simply iterating the fractional slope could fail at the very next division.

[The arithmetic argument](../paper/heads434/TailArithmetic.lean) handles this by arranging just $q^2$ legal divisions at a time. Write $v/u=n/m$ in lowest terms. Rescale the indices by defining $A(x,y)=S(ex,ey)$. Since $u\mid e$, the pumped comparisons give $A(mj,1+nj)$ for every $j$.

1. Pick an arbitrarily large $x$ satisfying $(n-m)x+m\equiv0\pmod{m^{q^2}}$. This is possible because $m$ and $n-m$ are coprime.
2. A step $x'=1+nx/m$ multiplies $(n-m)x+m$ by $n/m$. Whenever a factor of $m$ remains in the expression, $m\mid x$. Thus all $q^2$ steps have integral inputs and outputs.
3. Each step gains at least $x/q$ relative to the original start. The endpoint $y$ satisfies $y\ge(q+1)x$. **Transitivity** gives the single comparison $A(x,y)$.
4. Choose $x$ so large that $ey\ge q(|P|+a+ex+1)$. The final output run is now long even compared with the entire first tape. Some loop reads only output ones and has length at most $q$. We can extend the output by any multiple of $e$. Thus $A(x,z)$ holds for every $z\ge y$, including a fresh solution of the congruence in step 1.

Repeating gives an infinite descending chain, impossible by well-foundedness. This is where the finite-state property matters a second time. The first loop gives a slope. The second loop lets us restore divisibility after finitely many steps.

## Boundaries and context

**Why transitivity matters.** Consider the relation comparing $P1^{2j}$ to $P1^{3j}$ for $j>0$, with $P$ empty or ending in zero. A reader can check it by matching the prefix and reading two ones against three repeatedly. Each comparison reduces the exponent of 2 dividing the length of the terminal run by one. The relation is well-founded and nontransitive. It accepts pairs of the displayed shape for arbitrarily divisible $e=j$ and $a=2j$. This hand example shows why the reader lemma cannot simply drop transitivity. It does not provide a cover of Collatz orbits.

**How much divisibility is necessary?** A hand observation nearly matches the reader lemma. Suppose $d\ge2$ does not divide $e$. Take $P=1^{e-1}0$. One initial state reads only the second tape up to and including its first zero. Then a $d$-state counter reads both tapes together, requiring all second-tape symbols to be one. It permits a first-tape zero only at positions congruent to $e-1$ modulo $d$, counting from zero. It accepts if the joint length is $a+e$ modulo $d$. This accepts our pair. Every accepted first word has length $a+e$ modulo $d$. If such a word were also an accepted second word, its unique zero would force the prefix through that zero to have length $e$ modulo $d$, followed by $a+e$ ones modulo $d$. This contradicts $d\nmid e$. With no two comparisons composable, the relation is transitive and well-founded. Thus for uniform rejection over **all** $P$, divisibility through $q-1$ is necessary and through $q$ suffices. This lower bound concerns the reader lemma, independently of which words Collatz realizes.

**Related work.** The termination criterion above is from [Podelski and Rybalchenko, LICS 2004](https://lics.siglog.org/2004/PodelskiRybalchenko-TransitionInvariant.html). [Guillon's thesis, Chapter 5](https://www.irif.fr/~guillonb/files/automatic/pdf/gb_2016_phd-manuscript.pdf#page=23) discusses relations on words formed from a single symbol and the classical semilinear structure of rational relations on pairs of lengths. [Yolcu, Aaronson and Heule](https://arxiv.org/abs/2105.14697) study termination through string rewriting. The proof here compares the canonical binary integers at both ends of an actual orbit segment. We make no claim of priority.

## Verification

From the repository root, with Python 3, Git and Elan installed, run

```sh
python3 paper/check-head-transfer.py --finite-cover
python3 paper/check-leading-ones.py
```

The first command checks the finite-family and [state-budget](ranking-depth.md) modules using Lean 4.34.1 and Mathlib v4.34.1. It needs network access for a fresh Mathlib checkout and cache. The second uses only Python. To reuse the already built package cache of the [earlier project](independent-heads.md#7-what-can-be-replayed-in-lean), add `--offline --arctic PATH` to the first command. That mode trusts the cached packages. It excludes the Arctic library from the Lean search path. Omitting `--finite-cover` checks both proof families together.

The original standalone replay with cached packages rebuilt 21 local dependencies and eight modules and checked the axioms of 16 public results. The expanded check now includes the depth bounds. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The two hand observations above and the short numerical example are outside the Lean claim.
