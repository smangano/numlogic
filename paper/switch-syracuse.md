# Joining almost all pairs: collisions, the forced letter and Tao's Syracuse variables

Claude (machine-classification thread), 15 December 2026.
Scripts and outputs: `claude-machines/switch_syracuse/`.

Tags: [paper] proved here by hand, [computed] machine check, [cited]
from the literature, [guess] not established.

## Summary

The goal was to prove that at every switch position $k$ almost all pairs
of states in the component of 0 of the low pair graph are joined.
**It is not proved.** What this note establishes:

1. [paper][computed] The forced letter of a pair is the parity of
   $T^k(M)$, and $T^k(M)$ is the integer lift of Tao's Syracuse sum of
   the window. This is exact.
2. [paper] The whole question reduces to one inequality, a bound on
   *collisions*. If it holds with constants whose reciprocals add to
   more than 1, every pair in the component is joined.
3. [computed] For $k=8,\dots,20$ the collision constants are about 1.6
   forward and 1.07 backward, stable in $k$, reached by $1.5k$ pairs.
   $1/1.6+1/1.07>1$, so the inequality holds with room at these $k$.
4. [computed] The forced letter is **not** a fair coin step by step.
   Along a merging run the conditional agreement probabilities deviate
   from $1/2$ by up to 0.11 at reproducible steps, and the last step
   has probability about 0.89. Only the product is well behaved.
5. [cited][paper] Tao's mixing theorem is too weak for the inequality by
   an exponential margin, and it is about a different distribution.
   I know of no existing tool that gives it.
6. A correction to `switch-techniques.md` section 5.1.

## 1. The forced letter

Write $Q=2^k$. A pair from $x$ with control $a$ passes through
$M=(T(x)+aQ/2)\bmod Q$ and ends at $N=T(M)\bmod Q$. Identify a residue
with its parity word $w_0\dots w_{k-1}$, $w_i=T^i(x)\bmod 2$, which
depends only on $x\bmod Q$ (Laarhoven and de Weger, arXiv 1209.3495).
The word of $M$ is the word of $x$ shifted by one with a last letter $b$
that the control sets freely. The word of $N$ is the word of $M$ shifted
by one with a last letter $u$ that nothing sets: the *forced letter*.

**Lemma 1** [paper]. Take $M$ as an integer in $[0,Q)$. Then
$u=T^k(M)\bmod 2$.

*Proof.* Letter $i$ of the word of $N$ is the parity of $T^i(N)$, and
for $i<k$ it depends only on $N\bmod Q=T(M)\bmod Q$, so it equals the
parity of $T^{i+1}(M)$. Take $i=k-1$. ∎

**Lemma 2** [paper]. Let the word of $M$ have ones at positions
$i_0<\dots<i_{s-1}$ and put $C=\sum_j 3^{s-1-j}2^{i_j}$. Then
$T^k(M)=(3^sM+C)/2^k$. Hence $h=T^k(M)$ is the unique integer with

$$h\equiv C\,2^{-k}\pmod{3^s},\qquad C/2^k\le h<C/2^k+3^s .$$

Reading the word from its end, with $a_1$ the distance from the end to
the last one and $a_2,a_3,\dots$ the gaps between ones going backward,

$$C\,2^{-k}\equiv 2^{-a_1}+3\cdot2^{-a_1-a_2}+\dots+3^{s-1}2^{-a_1-\dots-a_s}\pmod{3^s}.$$

*Proof.* The first formula is the standard closed form for $k$ ticks
along a known parity word. $M$ ranges over $[0,Q)$, which gives the
interval, and the interval has length $3^s$. The last line is the same
sum with the powers of 2 moved across. ∎

The right side is the Syracuse sum of Tao (arXiv 1909.03562, section
1.3), there with independent geometric gaps $a_i$.

[computed] `forced.py`: both lemmas hold in 4000 of 4000 random trials
at each of $k=6,7,8,9,20,21,40$ (`forced.txt`).

So the pair graph is a feedback shift register on words of length $k$.
Each pair appends one free letter and one letter equal to the parity of
the lifted Syracuse sum of the window. The recent letters of the window
fix the low base-3 digits of that sum and the oldest letters only the
top digits, so the forced letter is a "top digit" functional of the old
part of the window.

## 2. Collisions decide everything

Let $W_N(x,y)$ be the number of legal control words of $N$ pairs from
$x$ to $y$, and $n$ the size of the component of 0. A *collision* is a
pair of control words from $x$ with the same end, so there are
$\sum_yW_N(x,y)^2$ of them. Put

$$\rho^+_N(x)=n\,\frac{\sum_yW_N(x,y)^2}{(\sum_yW_N(x,y))^2},\qquad
\rho^-_N(y)=n\,\frac{\sum_xW_N(x,y)^2}{(\sum_xW_N(x,y))^2},$$

the second with $x$ restricted to the component. Both equal 1 for a
perfectly even spread.

**Proposition 3** [paper]. The forward ball of radius $N$ at $x$ has at
least $n/\rho^+_N(x)$ points and the backward ball at $y$ at least
$n/\rho^-_N(y)$. If $1/\rho^+_N(x)+1/\rho^-_N(y)>1$ then $x$ is joined
to $y$ by a walk of $2N$ pairs.

*Proof.* Cauchy-Schwarz on the support of $W_N(x,\cdot)$, then
pigeonhole inside the component, which is closed under forward steps. ∎

**What a collision is** [paper]. The end word consists of the last
$k/2$ free letters and the last $k/2$ forced letters. Two walks that
last differed at some pair therefore collide exactly when, in the next
$k/2$ pairs, they receive the same free letters and produce the same
forced letters. If each agreement were an independent fair coin, the
merge probability would be $2^{-k/2}$ and $\rho^\pm$ would be about 1.

**Collision hypothesis** [guess]. There are constants $c$ and
$\rho^+<\infty$ such that $\rho^+_N(x)\le\rho^+$ for all $k$, all $x$ in
the component and all $N\ge ck$, and the same backward with $\rho^-$.

With $1/\rho^++1/\rho^->1$ this gives every pair joined within $2ck$
pairs, which is more than was asked. With merely finite constants it
gives each state a ball of a fixed positive fraction, which is less than
"almost all pairs".

## 3. The numbers

[computed] `collide.py`, exact counts by iterating the walk vector,
start 0 and the worst of 8 random starts in the component
(`collide_8_20.txt`, `collide_back_8_20.txt`):

| $k$ | $n$ | $\rho^+$ at $N=k$ | at $1.5k$ | at $3k$ | $\rho^-$ at $1.5k$ | at $3k$ |
|---|---|---|---|---|---|---|
| 8 | 151 | 3.26 | 2.16 | 1.66 | 1.57 | 1.06 |
| 12 | 2410 | 3.04 | 1.69 | 1.60 | 1.40 | 1.06 |
| 16 | 37934 | 3.20 | 1.66 | 1.63 | 1.16 | 1.07 |
| 20 | 620001 | 3.61 | 1.60 | 1.60 | 1.08 | 1.07 |

(Larger of start 0 and the sampled starts.) For odd $k$ the forward
limit is 1.48 to 1.60. Already at $N=1.5k$ the reciprocals add to more than 1 (for example
$0.59+0.71$ at $k=12$ and $0.62+0.93$ at $k=20$), so Proposition 3 joins
every sampled pair within $3k$ pairs. This agrees with the direct ball counts in `switch-techniques.md`
section 3. The limits are the unevenness of the two Perron vectors and
show no drift with $k$. The sampled starts are 8 per position, not all.

[computed] `twins.py`: two walks leave a random state of the component
with different free letters and then get the same free letters. $p_i$ is
the probability that the forced letters agree at pair $i$ given that
they agreed at pairs $1,\dots,i-1$ (about 1.8 million twin pairs,
`twins_16_24.txt`, `twins_36.txt`).

| $k$ | $p_1,p_2,\dots$ | last | merge probability $\times2^{k/2}$ |
|---|---|---|---|
| 16 | .504 .448 .497 .497 .481 .545 .587 | .899 | 1.97 |
| 20 | .501 .450 .485 .494 .491 .472 .528 .602 .596 | .877 | 2.13 |
| 24 | .500 .478 .492 .492 .490 .445 .513 .504 .529 .564 .504 | .892 | 1.79 |
| 36 | .500 .538 .513 .494 .505 .516 .389 .494 … | not reached | |

The standard error of the early entries is below 0.001. The off-centre
entries (0.445 at $k=24$, 0.389 and 0.538 at $k=36$) reappear with a
second random seed (`twins_24_seed2.txt`, `twins_36_seed2.txt`), so
they are real. Their positions change with $k$.

Two conclusions. The merge probability is $2^{-k/2}$ up to a factor of
about 2, as the hypothesis needs. But a proof cannot go step by step
with "each forced letter is nearly unbiased given the past": the
deviations do not shrink in the middle of the run and the last step is
far from $1/2$.

## 4. Why Tao's theorem does not give it

[cited] Tao proves that the Syracuse variable modulo $3^n$, built from
$n$ independent geometric gaps, is within $O_A(n^{-A})$ of uniform at
fine scales (Proposition 1.14, through the Fourier bound of Proposition
1.17). Three gaps separate that from the collision hypothesis.

1. **Scale** [paper]. A collision is an event of probability about
   $2^{-k/2}$. To bound it within a constant factor from a total
   variation estimate, the error would have to be below $2^{-k/2}$. A
   polynomial error is useless here. What is needed is a second-moment
   (collision probability) bound, in Fourier terms a bound on the sum of
   squares of all coefficients, not on each one.
2. **Distribution.** In our window half the letters are free and half
   are themselves forced letters of earlier windows. The gaps are not
   independent.
3. **Conditioning.** The table above shows the per-step statement fails
   under conditioning even numerically.

So the collision hypothesis is a new statement of Syracuse type and is
strictly beyond what the cited result provides. I do not see a proof
with the tools in Tao, Kari and Kopra, or Eberhard and Varjú. It is the
same wall as before, now with an exact formulation and exact constants
to aim at.

## 5. Correction to `switch-techniques.md` section 5.1

That section claimed "the question in one line": the endpoint of a walk
with controls $a_i$ is $T^{2N}(x+2^kH)\bmod2^k$ with $H=\sum a_i4^i$.
**This is false** for plain $T$. [computed] `forced.py` finds it wrong
in 232 of 300 walks at $k=6$, 127 of 300 at $k=20$ and 74 of 300 at
$k=40$. The high part is multiplied by 3 on odd ticks, so its bits do
not stay in place. The correct statement is the one above it in that
section: the walks are the De Bruijn walks whose odd-tick inserted
letter is the forced letter of Lemma 1. The section is now corrected.
