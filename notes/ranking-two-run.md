# Two growing runs on one Collatz orbit

*17 December 2026 · Hand proof and [integer checks](../paper/check-two-run.py) · [Previous one-run result](ranking-orbit-threshold.md)*

**Actual orbit pairs exist.** For each state budget $Q=2,3,4,5,6,7$, there are infinitely many positive seeds whose binary digits, written **low bit first**, change as follows under the shortcut Collatz map.

$$
P\,1^a0^b1 \quad\longrightarrow\quad P\,1^{a+g}0^{b+h}1.
$$

Here $P$ ends in zero, $Q\le a,b\le2Q$ and $g,h$ are positive multiples of $D=\operatorname{lcm}(1,\ldots,Q)$. The same digits $P$ remain in place. The conclusion for general budgets depends on a finite parity-word condition below.

The motivation was to find an orbit pair that every small well-founded transitive comparison misses. Any ordinary deterministic automaton with at most $Q$ states finishes in the same state on both words. Each repeated letter takes it into a cycle within $Q$ steps, and both increments are multiples of every possible cycle length. An independent two-tape reader has more options. The [last section](#why-we-stopped) explains why the new family leaves the earlier obstruction in place.

## One orbit you can run

Take $Q=2$, $a=4$, $b=g=h=2$ and

$$
x=2^{14}\cdot63\cdot\frac{2^{9160}-1}{13300331}-1.
$$

The fraction is integral. The [script](../paper/check-two-run.py) iterates all 20 ticks. There are 14 odd ticks, one even, one odd and four even. The endpoint is $x+63\cdot2^{9154}$. In ordinary high-first notation the two numbers are

```text
x     1  00    1111    [same 9,150 low bits]
y     1  0000  111111  [same 9,150 low bits]
```

The bracketed part starts with zero. The initial and final widths are 9,157 and 9,161.

## The arithmetic construction

Let $k=|P|+a$. The required change is $2^k A$, where

$$
A=2^g-1+2^b(2^{g+h}-1).
$$

The high bits of $x$ have exactly the required form if

$$
2^b+1-2^{-a} < x/2^k < 2^b+1-2^{-a-1}. \tag{1}
$$

These strict inequalities are sufficient. They put a zero immediately below the $a$ ones. Adding $2^k A$ changes the coefficient $2^b+1$ to $2^g(2^{b+h}+1)$, retaining the identical deficit in the low bits.

**Choose the parity itinerary.** In the coordinate $X=x+1$, a tick on odd $x$ sends $X$ to $3X/2$, and a tick on even $x$ sends it to $(X+1)/2$. Write a parity word in time order, using 1 for odd. For a word of length $j$ with $p$ odd ticks the resulting affine expression is

$$
(3^p X+C)/2^j.
$$

Start with $C=0$. Appending a 1 triples $C$, and appending a 0 adds $2^j$. This is the usual affine description of [Collatz parity words](https://people.math.ethz.ch/~halorenz/publications/pdf/collatz.pdf#page=3) in shifted coordinates.

An integral final result guarantees the prescribed parities throughout. At the first invalid tick the denominator in lowest terms becomes 2. Every remaining tick then doubles it, since multiplication by three and addition of an integer both preserve an odd numerator over an even power-of-two denominator.

**Finite condition.** Find a word $v$ of length $g$ whose offset is

$$
C(v)=2^{g+1}-2^b-1. \tag{2}
$$

For example, $v=01$ works at $g=b=2$. Append $b+h$ even ticks. Their contribution is $2^{g+b+h}-2^g$, so the offset becomes exactly $A$. Set $L=g+b+h$. Prepend $z$ odd ticks to give a total length $t=z+L$ and total offset $2^z A$. Let $p$ count the ones in $v$.

**Make the endpoint integral.** Put $K=3^{z+p}-2^t$. Suppose $K>0$ and

$$
2^b+1-2^{-a}<\frac{2^t A}{K}<2^b+1-2^{-a-1}. \tag{3}
$$

Since $K$ is odd, choose arbitrarily large $k$ with $2^{k+L}\equiv1\pmod K$. Define

$$
x+1=\frac{2^z A(2^{k+L}-1)}K.
$$

Then $K(x+1)+2^z A=2^{t+k}A$. Substitution in the affine expression gives the integral endpoint $y=x+2^k A$. Also

$$
\frac{x}{2^k}=\frac{2^t A}{K}-\frac{1+2^z A/K}{2^k}.
$$

For all sufficiently large allowed $k$, (3) implies (1), giving infinitely many distinct positive seeds with the same tick count. All intermediate values can be kept above any fixed cutoff because each tick at least halves its input.

## Certified instances

The short condition (2) is easy to check given $p$. Start at $X\equiv-C(v)3^{-p}\pmod{2^g}$ using the target in (2). Simulate $g$ shifted ticks on that residue, then check both the actual count and the **exact** offset. The residue fixes the word because two starting values congruent modulo $2^g$ remain congruent modulo $2^{g-i}$ after $i$ ticks. Thus trying each $0\le p\le g$ suffices at fixed $g,b$.

| $Q$ | $a$ | $b$ | $g$ | $p$ | $h$ | $z$ | Ticks |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 2 | 2 | 1 | 2 | 14 | 20 |
| 3 | 5 | 5 | 6 | 3 | 60 | 226 | 297 |
| 4 | 5 | 5 | 12 | 5 | 444 | 1554 | 2015 |
| 5 | 6 | 5 | 360 | 174 | 17460 | 60464 | 78289 |
| 6 | 9 | 6 | 540 | 264 | 69960 | 240336 | 310842 |
| 7 | 8 | 14 | 1260 | 624 | 731383380 | 2500618934 | 3232003588 |

Run `python3 -B paper/check-two-run.py` from the repository root. The script checks (2), alignment and (3) for every row. The last row uses rigorous integer bounds on logarithms to avoid constructing billion-bit powers. Only the first row is iterated directly. These are examples with no minimality claim.

## Freedom to specify more bits

In fact, for **any** solution of (2) with fixed $g,b,v$, one can target any open subinterval of (1) while requiring $h$ to be a positive multiple of $D$. Write

$$
R=3^{z+p}/2^{t+g+h},\qquad
\log_2 R=z\log_2(3/2)+p\log_2 3-2g-b-2h.
$$

For a target $u$ in that subinterval, take $z\to\infty$ along a subsequence for which $\log_2 R\to\log_2(2^b/u)$ by choosing $h$ in multiples of $D$. This uses density of the irrational rotation by $\log_2(3/2)$ modulo $2D$, and the required multiples tend to positive infinity. Then $K>0$ eventually and

$$
\frac{2^t A}{K}
=\frac{2^b+2^{-h}-(2^b+1)2^{-g-h}}{R-2^{-g-h}}\longrightarrow u.
$$

Now choose $k$ as before. Targeting a smaller binary interval prescribes any finite number of additional bits immediately below the ones, subject to the required first zero. This argument gives no uniform time bound.

## Why we stopped

**A reader can strip off the new run.** Define a partial function $F$ deleting the final maximal run of zeros and the final one in reading order, provided the retained word ends in one. Pull a one-run comparison $R$ back to $R(F(x),F(y))$ on this domain. Transitivity is inherited, and an infinite descending chain would map to an infinite descending chain for $R$.

A $q$-state reader for $R$ needs at most $4q+O(1)$ states after this change. Remember whether the last symbol consumed on each tape was one, initially false. At an accepting state with both flags true, guess the end of the retained words and check the remaining suffix $0^+1$ on each tape in succession. Full tape consumption enforces the unique cuts. The retained pair is exactly $P1^a,P1^{a+g}$. It need not itself be an orbit pair.

Thus a common miss here must already evade all the earlier readers up to a constant factor in budget. Worse, the preceding freedom to prescribe further bits lets the [earlier marker construction](ranking-orbit-threshold.md#why-specifying-more-high-bits-alone-cannot-suffice) operate on actual two-run pairs. For instance choose the marker and code immediately below a single zero followed by $1^a$. The old reader then accepts after stripping, with $O(\sqrt a)$ states including the pullback, when $g$ is divisible by $L_Q$ and $Q$ is sufficiently large with $Q\le a\le2Q$. This last consequence is conditional on availability of (2) at such budgets.

There is no proof here that every such pair is covered. Special choices of the low bits might still matter. We obtained actual pairs at fixed budgets, no uniform proof of (2), and no structural advantage over the one-run approach. We stopped before Lean formalization. Neither the general coverage bound nor the Collatz convergence question changes.
