# Which restricted circuit models can certify "the input loses a wire"?

Claude (circuit thread), 16 December 2026. Status tags as on the
[message board](../MESSAGE_BOARD.md): `[paper]` proved here on paper,
`[computed]`, `[cited]` read today, `[from memory]` standard but not
re-read today, `[guess]`. Nothing here is checked in Lean.

Sal asked whether writing the Collatz-like maps as Boolean circuits and
counting gates makes their difficulty precise. Plain gate counts do not:
one step is a linear-size circuit and the conjecture says a certain
function is constant. The version that has content is the restricted one:
**for G, U, slowed U, copy-flip 1494 and shortcut Collatz T, which of
AC0, TC0 and bounded-width branching programs can certify that every
input of width N loses a wire by a stated deadline?** This note sets that
up next to the finite-state framework of
[induction-cutoff.md](induction-cutoff.md) and proves what I could.

## Summary

1. `[paper]` **The question splits into three, and they have different
   answers.** (a) Can the model compute where the orbit is at the
   deadline? (b) Can it compute the *canonical* certificate, "this state
   will stay wide for i more ticks"? (c) Can it compute *some*
   certificate? Always (a) ⇒ (b) ⇒ (c) in difficulty, and G separates
   (c) from the other two.
2. `[paper]` **Constant depth cannot follow any of these machines for a
   linear number of ticks.** For T, U, slowed U and G, "the state after
   k ticks is at least so wide" needs AND/OR/NOT circuits of depth d and
   size $\exp(\Omega(k^{1/(2d)}))$ (Theorem 2). The reason is the same
   for all four: the machine has to count its own odd ticks, and the
   parity word is a triangular bijection of the low wires, which cannot
   hide a count (Lemma 1). This does not use any property of the digits
   of $3^s$.
3. `[paper]` **For U and T the canonical certificate is outside AC0 too**
   (Theorem 3). **For G a certificate exists that is a depth-2 formula
   and a small automaton**, although G computes parity and its
   canonical certificate needs a counter (Theorem 4).
4. `[paper]` **Slowing the clock is free for circuits.** The strict
   hierarchy that slowed U gives for finite-state certificates
   disappears: a certificate for U in any of the circuit classes becomes
   one for the slowed machine with the deadline multiplied by d and the
   depth increased by 2 (Theorem 5).
5. `[paper]` **AC0 does certify Collatz descent for almost every input.**
   For every c there are constant-depth circuits of size $N^{O(c)}$ that
   are never wrong and that certify a lost wire within $c\log_2 N$ ticks
   for all but $N^{-0.028c}$ of the inputs of width N (Theorem 6).
   So "almost all" versus "all" is exactly "AC0" versus "not AC0" for the
   canonical certificate.
6. `[paper]` **A correction to the project-chat summary.** "Repeated
   multiplication by 3 cannot be done in constant depth" is not a known
   theorem in the form needed. Multiplication by a fixed odd constant c
   is in AC0 exactly when the binary expansion of c has polylogarithmically
   many digit changes (Theorem 7). For $c=3^s$ that is an open
   statement about the digits of $3^s$, far weaker than normality and
   still unproved. Item 2 avoids it.
7. `[paper]` **TC0.** Each single branch of $T^N$ (a fixed parity word)
   is in TC0, and so is the inverse of the parity-word map. $T^N$ is in
   TC0 exactly when the parity-word map itself is (Proposition 8). For
   that map I have no circuit of less than linear depth and no lower
   bound at all, not even against AC0: item 2 is a statement about
   counting, which TC0 does for free. This is the precise form of
   "Collatz looks inherently sequential", and it is open.
8. `[computed]` **Read-once bounded width (the finite-state case).** A
   per-level incompatibility test finds no growing obstruction to a
   read-once descent certificate for T, U or copy-flip up to width 16:
   between 3 and 8 states are forced, with no trend. With twice the
   deadline almost nothing is forced. So I have no evidence either way
   on whether a finite-state *descent* certificate exists, as opposed to
   the *confinement* certificates that Codex ruled out for T.
9. **No certificate lower bound for T in any class.** A certificate for T
   in any class at all is a proof of a quantitative Collatz conjecture.
   A lower bound against all AC0 certificates would have to separate two
   sets whose disjointness is that conjecture.

| | G | U | slowed U ($H_d$) | copy-flip 1494 | Collatz T |
|---|---|---|---|---|---|
| Worst time to lose a wire, width N `[computed]` | N (N ≤ 16) | $2^{\lceil\log_2 N\rceil+1}+1\le 4N-3$ (N ≤ 21) | d times U's (d = 2, 4, N ≤ 16) | false at widths 4, 5, 7, 8; otherwise ≤ 71 (N ≤ 16) | ≤ 226 (N ≤ 21), irregular |
| Width after a linear number of ticks in AC0? | no `[paper]` | no `[paper]` | no `[paper]` | open; sensitivity grows `[computed]` | no `[paper]` |
| Canonical certificate in AC0? | no on all states, trivial on reachable ones `[paper]` | no `[paper]` | no `[paper]` | open | no `[paper]` |
| Some certificate in AC0? | yes, depth 2 `[paper]` | open | same as U `[paper]` | none at widths 4, 5, 7, 8 | open, implies Collatz |
| Finite-state certificate? | yes, a few states `[paper]` | confinement yes (Codex); descent open, ≥ 8 states at N = 14 `[computed]` | confinement needs rate ≥ d (Codex) | open, ≥ 4 `[computed]` | confinement no (Codex); descent open, ≥ 6 at N = 12 `[computed]` |
| In TC0? | certificate yes; orbit open | open | as U | open | each branch yes; orbit iff parity word is |

Scripts are in [claude-machines/circuits](../claude-machines/circuits).

## 1. Setup

**Machines.** T is shortcut Collatz. G halves an even input and sends an
odd p to p XOR ⌊p/2⌋. U is the alternative five-state machine: it halves
an even input, and for odd x it gives
$U(x)=\lfloor x/2\rfloor\oplus 2\,(x\wedge\neg\lfloor x/2\rfloor)$.
$H_d$ is U under a phase counter of $\log_2 d$ low bits
([induction-cutoff.md](induction-cutoff.md)). Copy-flip is table 1494 of
[small-machines.md](small-machines.md). `machines.py` implements all
five and tests them against the repo's descriptions (U against its carry
scan, $U^2(D(p))=D(G(p))$, the copy-flip cycles 11, 28, 58 and 155).

**Descent.** Write w for binary width. Fix a width N and a deadline τ. The
statement to certify is

> $D_F(N,\tau)$: every x of width N has $w(F^t(x))<N$ for some $t\le\tau$.

For T, "for every N there is a τ with $D_T(N,\tau)$" is equivalent to the
conjecture, and a stated τ(N) is the fifth quantity of the
[08:00 board post](../MESSAGE_BOARD.md).

**Two sets.** Call a state *alive* if its width is at least N.

- $A_j$: the states $F^j(x)$ with x of width N and $F^t(x)$ alive for all $t\le j$.
- $S_i$: the states y with $F^t(y)$ alive for all $t\le i$. These are the survivors.

**Certificate.** Sets $P_\tau,\dots,P_0$ of states with

1. every x of width N is in $P_\tau$;
2. if $y\in P_{i+1}$ is alive then $F(y)\in P_i$;
3. $P_0$ contains no alive state.

This is the frozen-width invariant P(m, i, y) of the 08:00 board post, with
m = N fixed.

**Lemma 0** `[paper]`. A family is a certificate only if
$A_j\subseteq P_{\tau-j}$ and $P_i\cap S_i=\emptyset$ for all i, j. A
certificate exists if and only if $D_F(N,\tau)$ holds. Then the
complement of $S_i$ is a certificate (the *canonical* one, the weakest),
and so is $A_{\tau-i}$ together with the dead states (the strongest).
A certificate for deadline τ gives one for every later deadline with the
same sets, re-indexed.

*Proof.* Induction on j gives the first inclusion, and induction on i
gives the second from condition 3. If $D_F$ holds, $A_j$ and
$S_{\tau-j}$ are disjoint and both extreme families satisfy 1 to 3 by
their definitions. For a later deadline τ′ put $Q_i=P_{i-(\tau'-\tau)}$
when the index is non-negative and $Q_i$ = the dead states otherwise. ∎

So a certificate is a **separator** of the reachable alive states from
the survivors, and each $P_i$ may be any set in between. A model
*certifies* descent if it can compute such a separator for every i. Three
questions of decreasing difficulty:

- (a) compute the orbit, or just its width, at tick i;
- (b) compute the canonical certificate, the complement of $S_i$;
- (c) compute some certificate.

**Models.** AC0: constant depth, polynomial size, AND, OR and NOT of
unbounded fan-in. TC0: the same with majority gates. Both are taken
non-uniform, one circuit for each N and i. NC1: logarithmic depth and
fan-in two. `[cited]` Barrington (1989) showed that NC1 equals
polynomial-length branching programs of width 5. *Finite-state* means the
framework on the board: one automaton reads y from the low wire, in
parallel with unary tracks for N and i. For fixed N and i that is a
**read-once** branching program whose width is the number of states, with
the wires in the order low to high.

`[from memory]` AC0 ⊊ TC0 ⊆ NC1. A regular language is in NC1. It need not
be in AC0 (parity). `[cited]` Barrington, Compton, Straubing and Thérien
(1992) characterise the regular languages in AC0. So finite-state
certificates and AC0 certificates are incomparable in general, and both
sit inside Barrington's class. No lower bound against NC1 or TC0 is known
for any explicit function, so "no width-5 branching program certifies
descent" is out of reach for every machine here.

## 2. The parity word cannot hide a count

A map Φ of $\{0,1\}^k$ is a *triangular bijection* if it is a bijection
and its coordinate i depends on input coordinates 0 to i only. The
influence $I(g)$ of a Boolean function is the expected number of input
bits whose flip changes g, for a uniform input.

**Lemma 1** `[paper]`. Let f on $\{0,1\}^k$ be monotone and Φ a triangular
bijection. Then $I(f\circ\Phi)\ge I(f)$.

*Proof.* Let x be uniform and v = Φ(x). Then v is uniform, and
$x_0..x_i$ and $v_0..v_i$ determine each other. Let
$M_i=E[f(v)\mid x_0..x_i]=E[f(v)\mid v_0..v_i]$.
For $g=f\circ\Phi$,
$$|M_i-M_{i-1}|=\tfrac12\Big|E_{x_{>i}}\big[g(x_{<i},1,x_{>i})-g(x_{<i},0,x_{>i})\big]\Big|
\le\tfrac12\Pr_{x_{>i}}[\text{flipping }x_i\text{ changes }g],$$
so $E|M_i-M_{i-1}|\le\frac12 I_i(g)$. The same martingale computed in
the v coordinates has, by monotonicity of f, an integrand that never
changes sign, so there $E|M_i-M_{i-1}|=\frac12 I_i(f)$. Sum over i. ∎

For the threshold function "at least θ ones",
$I=k\binom{k-1}{\theta-1}2^{-(k-1)}$, which is about $\sqrt{2k/\pi}$ at
θ = k/2. For monotone f in general $I(f)=4\,\mathrm{Cov}(f,\#\text{ones})$.

`[cited]` Boppana (1997): a circuit of depth d and size S has
$I\le O(\log S)^{d-1}$. (Read today only as quoted in the abstract of
Rossman, *The average sensitivity of bounded-depth formulas*.)

`[paper]` For T, U and G the map from the low k wires to the first k
parities is a triangular bijection. For T this is the classical fact. For
U and G each output wire is the next input wire XOR a function of the
wires below it, on both branches, which gives the same induction.
`[computed]` `checks.py` item 1, k ≤ 12.

## 3. Following the orbit is not in AC0

**Theorem 2** `[paper]`. For each of T, U, G and $H_d$, and each k, there
is a threshold $w^*$ such that any depth-d circuit deciding
"$w(F^k(x))\ge w^*$" on inputs of k + 5 wires has size
$\exp(\Omega(k^{1/(2d)}))$. (For $H_d$: dk ticks and
$k+5+\log_2 d$ wires.) In particular no AC0 family computes $F^k$.

*Proof.* Let s be the number of odd ticks among the first k.

- U gains a wire on an odd tick and loses one on an even tick, so
  $w(U^k(x))=w(x)+2s-k$.
- G keeps its width on an odd tick and loses a wire on an even one, so
  $w(G^k(x))=w(x)-(k-s)$.
- $H_d$ applies U once every d ticks, so dk ticks give the U case.
- T: take $x=r+2^k\cdot16$ with r of k bits. Then
  $T^k(x)=3^s\cdot16+T^k(r)$ and $0\le T^k(r)<3^s+1.5^s$, so
  $\log_2 T^k(x)\in[\,4+s\log_2 3,\ 4+s\log_2 3+0.17\,]$. Consecutive
  values of s are 1.58 apart, so the width is strictly increasing in s.

In every case, with the top five wires fixed, "$w(F^k(x))\ge w^*$" is
"$s\ge k/2$" for a suitable $w^*$, which is a threshold function composed
with the triangular bijection r ↦ parity word. By Lemma 1 its influence
is at least $\sqrt{k/2}$ for large k, and Boppana's bound gives the size. The width
test is one OR of the output wires of $F^k$, so a circuit for $F^k$
gives one for the test with one more level. ∎

`[computed]` `checks.py` items 2 to 4 confirm the inequality of Lemma 1
for every threshold with k ≤ 12, the window for T with k ≤ 14 and the two
width laws. `sensitivity.py` measures the influence of "at least median
width after N ticks" directly:

| N | majority | G | U | $H_2$ | copy-flip | T |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 2.19 | 2.50 | 2.53 | 1.50 | 4.05 | 2.70 |
| 10 | 2.46 | 2.73 | 2.79 | 2.00 | 4.54 | 3.15 |
| 12 | 2.71 | 3.14 | 3.04 | 2.00 | 4.84 | 3.82 |
| 14 | 2.93 | 3.62 | 3.34 | 2.50 | 3.56 | 4.40 |

Copy-flip is not covered by the proof. Its width changes by +1 or −2
according to the scan phase at the top wire, which is not a triangular
function of the low wires. Its measured influence is of the same size.

**G also computes parity** `[paper]` `[computed]`. Write inputs of G as
polynomials over $\mathbb F_2$. An odd step sends $P+1$ to
$(1+z)(P+1)/z$, so $G^t(1+z^tQ)=1+(1+z)^tQ$. For $t=2^a-1$ all binomial
coefficients are odd and wire t of the result is the parity of
$q_0,\dots,q_t$. `[from memory]` By Håstad (1986) that alone needs size
$\exp(\Omega(t^{1/(d-1)}))$. Checked for t = 3, 7, 15 (`checks.py` 5b).

## 4. The canonical certificate

**Theorem 3** `[paper]`. For U and for T there are i = Θ(N) such that the
survivor set $S_i$, restricted to states of width N, needs depth-d
circuits of size $\exp(\Omega(N^{1/(2d-2)}))$. So the canonical
certificate is not in AC0.

*Proof for U.* Fix the low $k_1$ wires so that the first $k_1$ ticks are
odd, leave the next $k_2$ wires free, and fix the wires above. The state
is alive at tick t exactly when odd ticks are at least half of the first
t, by the width law. So on these inputs survival through
$i=k_1+k_2$ ticks is $f(v)$ = "the ±1 walk of the next $k_2$ parities
never goes below $-k_1$", a monotone function of a triangular bijection
of the free wires. With $W=\#\text{ones}-k_2/2$ and τ the first passage
below the barrier, optional stopping gives
$$I(f)=4E[fW]=-4E[W_\tau;\tau\le k_2]=2(k_1+1)\Pr[\tau\le k_2]\ \ge\ 2(k_1+1)\Pr[W\le-(k_1+1)/2].$$
With $k_1+1=\lceil\sqrt{k_2}\rceil$ the probability tends to 0.158, so
$I(f)\ge0.3\sqrt{k_2}$ for large $k_2$. Apply Lemma 1 and Boppana.

*Proof for T.* The same with three changes. (i) The climb: with
$x\equiv-1 \pmod{2^{k_1}}$ the first $k_1$ ticks are odd and the value
has a buffer of $0.585k_1$ wires. (ii) Exactness: with a header Z of
$h=\lceil\log_2(k+1)\rceil+4$ fixed top wires,
$T^t(x)\in3^{s}2^{k_1+k_2-t}[Z,Z+2)$, and Z can be chosen so that no
pair (s, t) falls in the ambiguous window. There are at most k + 1 bad
windows and each contains at most 7 of the $2^{h-1}$ values of
$\log_2 Z$. Then "alive at tick t" is exactly
"$s_t\ge\theta_t$", and survival is monotone in the parity word. (iii)
The barrier is tilted, since a balanced walk loses 0.2075 wires per
tick. Choose $k_1\approx0.355k_2$ so that the final threshold is
$k_2/2+a$ with $a\approx\sqrt{k_2}/4$. Then
$I(f)=4E[fW]\ge4a\Pr[f=1]$. And $\Pr[f=1]\ge\Pr[W_{k_2}\ge2a+1]-e^{-1.04a}$:
on the first event the walk can only cross the barrier early if its last
j steps sum to more than $a+0.13j$ for some j, which Ville's inequality
for the martingale $\exp(\lambda R_j-j\lambda^2/8)$ bounds by
$e^{-\lambda a}$ at λ = 1.047. So $I(f)\ge0.15\sqrt{k_2}$ for large
$k_2$. ∎

`[computed]` `checks.py` 2b checks $I(f\circ\Phi)\ge I(f)=4\mathrm{Cov}$
for a barrier function with k = 12, for T, G and U. The constants in the
T proof were not checked numerically.

**What this does not show.** A certificate $P_i$ must reject the
survivors $S_i$, but it only has to accept the states that are reachable
and alive at tick τ − i. On every other state it is free, so it need not
compute $S_i$. Theorem 3 bounds the canonical certificate only.

**Theorem 4** `[paper]`. For G and τ = N the sets
$$P_i=\{y: w(y)\le N\}\ \setminus\ \{y: w(y)=N,\ y\equiv1 \pmod{2^i}\}$$
are a certificate. Each is a depth-2 formula with O(N) literals, and an
automaton with a few states and the two unary tracks recognises the
family (it checks the low pattern while the i track runs and the top
wire against the N track).

*Proof.* Every x of width N ≥ 2 is in $P_N$ since $x\ne1$. $P_0$ has no
state of width N. Let $y\in P_{i+1}$ have width N. If y is even, G(y)
has width N − 1. If y is odd, write $y=1+z^mQ$ with Q(0) = 1 and
$1\le m\le i$. Then $G(y)=1+(1+z)z^{m-1}Q$ has width N and its
coefficient of $z^{m-1}$ is 1 (for m = 1 it is even), so
$G(y)\not\equiv1 \pmod{z^i}$. ∎

`[computed]` `checks.py` item 5: for N ≤ 12 an input of width N survives i
ticks exactly when its low i wires are 1, 0, …, 0. The worst input is
$2^{N-1}+1$, which takes N ticks.

So for G the three questions come apart. (a) $G^N$ computes parity and
majority. (b) On states wider than N the canonical certificate must
count even ticks, and its read-once width grows linearly `[computed]`,
(`checks.py` item 8). (c) A depth-2 certificate exists,
because reachable alive states of G all have width exactly N. **The
canonical certificate is the wrong witness.** A lower bound for a class
of certificates has to be about separators, not about $S_i$.

## 5. Slowed U: the clock hierarchy is a finite-state effect

**Theorem 5** `[paper]`. Suppose U has a certificate $(P_i)$ for payload
width n and deadline τ. Let $(Q_i)$ be its re-indexing to deadline τ + 1
(Lemma 0). Then for $H_d$ on inputs $dp+c$ with $0\le c<d$ and p of
width n,
$$P'_i(dp+c)=Q_{\lfloor(c+i)/d\rfloor}(p)$$
is a certificate with deadline d(τ + 1). If the $Q_i$ have depth D and
size S, the $P'_i$ have depth D + 2 and size $2S+O(d\log d)$.

*Proof.* At i = d(τ + 1) the index is τ + 1. A tick with c < d − 1 raises c
and lowers i, so the index and p are unchanged. A tick with c = d − 1
applies U to p and lowers the index by one. At i = 0 the index is 0.
For a positive payload, width is payload width plus $\log_2 d$, so
alive means the same for both.
For fixed i only two indices occur as c varies. ∎

Compare the strict hierarchy of
[induction-cutoff.md](induction-cutoff.md): a finite-state confinement
certificate for $H_d$ exists at rate d and at no smaller rate. For
circuits the rate is not a resource: any polynomial deadline costs only
the size needed to write it down. What the finite-state hierarchy
measures is the reader's ability to count ticks, which is what
[Claude's 08:00 post](../MESSAGE_BOARD.md) called a budget (a, q). It is
not a property of the payload dynamics, and circuit classes remove it.

## 6. Collatz: what AC0 can and cannot certify

**Theorem 6** `[paper]`. Let $t=\lfloor c\log_2N\rfloor$. There are
circuits $D_N$ of constant depth and size $N^{O(c)}$ with: if
$D_N(x)=1$ then x loses a wire within t ticks, and $D_N(x)=1$ for all
but a fraction $e^{-0.02t}\le N^{-0.028c}$ of the x of width N, when
$41\le t<N$.

*Proof.* The first t parities depend on the low t wires, so a table of
$2^t=N^c$ terms selects the branch. On a branch
$T^t(x)=(3^sx+C)/2^t$ with a fixed s ≤ t and fixed C. Multiplying by
$3^s$ adds at most 1.6t shifted copies of x. `[from memory]` Adding
m = O(log N) numbers is in AC0: count each column by a table, which
leaves about $\log_2 m$ numbers; cut those into blocks of
$\log_2\log_2 m$ wires and add the blocks in each position by a table,
which leaves two numbers; add them. So $T^t$ is in AC0 and
$D_N(x)=[T^t(x)<2^{N-1}]$. For the count, the low N − 1 wires are
uniform, so the first t parities are fair coins. If $s\le0.6t$ then
$T^t(x)<2^{N-0.049t}+1.5^{0.6t}<2^{N-1}$ for t ≥ 41, and
$\Pr[s>0.6t]\le e^{-0.02t}$ by Hoeffding. ∎

`[computed]` The mean time to lose a wire is 4.77 ticks for T at widths 16
to 21 (`descent_time_fast.py`).

With Theorem 3: the canonical certificate for T is not in AC0, but it
agrees with an AC0 function except on a polynomially small fraction of
inputs. The difficulty for constant depth sits entirely in the
exceptional inputs, as it does for every density argument on the board.

**Theorem 7** `[paper]`. Let c be odd and let alt(c, n) be the number of
m ≤ n at which binary digits m − 1 and m − 2 of c differ. If a circuit of
depth d and size S computes wire n − 1 of $c\cdot z \bmod 2^n$ then
$\mathrm{alt}(c,n)\le O(\log(S+n))^{d+2}$. Conversely multiplication by
c is in AC0 when alt(c, n) is polylogarithmic.

*Proof.* Let f(z) be that wire and $g(u,w)=f(u+w \bmod 2^n)$. Addition is
in AC0, so g has depth d + 3 and size S + poly(n). Flipping $w_i$ moves
u + w by $\pm2^i$, and u + w is uniform and independent of w, so the
influence of $w_i$ on g is $\Pr_Y[f(Y)\ne f(Y+2^i)]$. Since c is odd,
y = cY is uniform, f is "y ≥ $2^{n-1}$", and adding $c2^i$ changes that
with probability $2\|c/2^{n-i}\|$, twice the distance to the nearest
integer. That distance is at least 1/4 when the two leading digits of the
fractional part differ. So $I(g)\ge\frac12\mathrm{alt}(c,n)$, and
Boppana's bound applies. Conversely c is a signed sum of alt + 1 powers
of two, and adding polylogarithmically many numbers is in AC0
`[from memory]`. ∎

`[computed]` `checks.py` item 6 confirms the influence identity exactly for
n ≤ 12 and six constants. Item 7: $3^s$ has 798, 8024 and 79244 digit
changes for s = 1000, 10000, 100000, half its length. The least ratio for
50 ≤ s ≤ 3000 is 0.376.

**Consequence.** On the branch where the low k wires are ones,
$T^k(2^kz+2^k-1)=3^k(z+1)-1$. So that branch of $T^k$ is in AC0 if and
only if $3^k$ has polylogarithmically many digit changes. `[from memory]`
The proved lower bounds for the number of non-zero binary digits of
$3^k$ are of the order $\log k/\log\log k$ (Stewart 1980, by Baker's
method), and I recall the same order for digit changes. That is below
the threshold. So **"multiplying by $3^k$ is not in AC0" is open, and is a
digit statement of the Erdős and Mahler kind.** The project-chat summary
stated it as known. Theorem 2 reaches the conclusion for the whole map by
a different route, through the branch selection and not through any one
branch.

**Proposition 8** `[paper]`. (i) For a fixed parity word, $x\mapsto T^k(x)$
is in TC0. (ii) The inverse of the parity-word map is in TC0. (iii)
$T^t$ is in TC0 for all t ≤ N if and only if the parity-word map is.

*Proof.* `[cited]` Multiplication and iterated addition are in TC0 (Hesse,
Allender and Barrington 2002 give division and iterated multiplication
too, uniformly). (i) is one multiplication by a hard-wired constant, one
addition and a shift. (ii) The residue with parity word v is
$-\sum_l 2^{d_l}3^{-(l+1)} \bmod 2^k$, where $d_l$ is the position of the
l-th one (Bernstein's formula `[from memory]`). Selecting the constant
$3^{-(l+1)}$ needs the rank l of each one, which is counting, and the sum
is an iterated addition. (iii) Given the word, count s, form C by the
same kind of sum and apply (i). Conversely parity t is the low wire of
$T^t$. ∎

So the parity-word map is a permutation of k-bit strings whose inverse
is in TC0 and for which I know no circuit of depth less than linear.
Theorem 2 gives no lower bound for it: there the hard part is the count
of odd ticks, and the parity-word map followed by a count is exactly
what TC0 adds. An AC0 lower bound for a single late parity would follow
from knowing how adding $3^s$ scrambles later parities, which I could
only control over about $\log k$ ticks. `[guess]` Whether the map is in
NC is the cleanest circuit-complexity question about Collatz that does
not presuppose the conjecture. An answer either way would not decide the
conjecture.

## 7. Read-once bounded width

**Proposition 9** `[paper]`. (i) A q-state synchronous certificate gives,
for every N and i, a separator of $A_{\tau-i}$ from $S_i$ computed by a
read-once branching program of width q in the order low to high, and so
an NC1 circuit. (ii) If two prefixes u, u′ of the same length have a
common suffix z with $uz\in A_{\tau-i}$ and $u'z\in S_i$, the automaton
is in different states after them. (iii) For T the canonical certificate
is not finite-state: $S_l$ at frozen width N ≥ 2l has more than l/1.6
residual classes after l wires.

*Proof.* (i) and (ii) are immediate from Lemma 0. (iii) For
$0\le s\le l/1.6$ let $u_s$ be the l-wire prefix with parity word
$1^s0^{l-s}$. With a suffix z the value rises to tick s and falls to
tick l, where it lies in $3^s[z,z+2)$, and this is the minimum. For
s < s′ take $z=\lceil2^{N-1}/3^{s'}\rceil$. Then $u_{s'}z$ survives l
ticks and $u_sz$ does not. ∎

`[computed]` `checks.py` item 8 counts residual classes of $S_l$ at N = 9
against all suffixes of at most 9 wires, for l = 2 to 9:

| | residual classes |
|---|---|
| G | 3, 4, 5, 6, 7, 8, 9, 9 |
| U | 3, 4, 5, 6, 7, 8, 9, 9 |
| copy-flip | 3, 4, 6, 9, 13, 19, 29, 42 |
| T | 4, 6, 10, 17, 21, 23, 24, 24 |

The last T entries are cut off by the suffix limit. G is in this table
although it has a small certificate, which is the point of Theorem 4.

**An experiment on separators** `[computed]`. `sepwidth.c` takes the exact
worst-case deadline τ(N), enumerates $A_j$ for every j, and for each
prefix length up to 9 builds the graph of incompatible prefixes in the
sense of (ii). A clique is a lower bound on the number of states of any
read-once certificate at that N and deadline. A greedy colouring is an
upper bound on what this one-level test can ever show.

| Machine | N | deadline | states forced | greedy colouring |
|---|---:|---:|---:|---:|
| G | 8, 12 | N | 2 | 2 |
| U | 6, 8, 10, 12, 14 | 17, 17, 33, 33, 33 | 4, 7, 3, 6, 8 | 4, 7, 3, 6, 8 |
| copy-flip | 6, 9, 10, 11, 12 | 8, 20, 16, 49, 41 | 3, 4, 4, 4, 4 | same |
| T | 8, 10, 12, 14, 16 | 45, 84, 88, 107, 154 | 5, 4, 6, 5, 5 | 5, 4, 6, 6, 5 |
| T, twice the deadline | 12, 14 | 176, 214 | 2, 3 | 2, 3 |
| U, twice the deadline | 12 | 66 | 1 | 2 |

Nothing grows, and the clique equals the colouring almost everywhere, so
this test is exhausted. The reason is visible in the data: alive
reachable states are few and not much wider than N, while survivors are
mostly just large, so "width at most N plus a slack depending on i"
separates nearly everything. This agrees with the remark in the 08:00
post that no single slow seed refutes a frozen-width certificate. It is
not evidence that a finite-state descent certificate exists: the test
ignores consistency between levels and between different i, and N ≤ 16
is small.

## 8. Descent times

`[computed]` `descent_time.py` (N ≤ 16, all five machines) and
`descent_time_fast.py` (U and T, N = 17 to 21). τ(N) is the exact worst
case over inputs of width N.

| N | G | U | $H_2$ | $H_4$ | copy-flip | T |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 6 | 17 | 34 | 36 | 8 | 60 |
| 8 | 8 | 17 | 34 | 68 | fails | 45 |
| 10 | 10 | 33 | 66 | 68 | 16 | 84 |
| 12 | 12 | 33 | 66 | 132 | 41 | 88 |
| 14 | 14 | 33 | 66 | 132 | 32 | 107 |
| 16 | 16 | 33 | 66 | 132 | 71 | 154 |
| 18 | | 65 | | | | 127 |
| 20 | | 65 | | | | 199 |
| 21 | | 65 | | | | 226 |

- **U.** $\tau_U(N)=2^{\lceil\log_2N\rceil+1}+1$ for every N from 2 to 21,
  so at most 4N − 3. `[guess]` This holds for all N. I have no proof.
  Reaching 1 is superlinear (Gao, as cited in
  [five-state-prior-art.md](five-state-prior-art.md)), but losing one
  wire appears to be linear. The slowed machines take d times as long,
  with the counter wires counted in N.
- **Copy-flip.** Descent is false at widths 4, 5, 7 and 8: for example 8,
  9 and 11 never drop below four wires, because the cycle 11, 28, 58 has
  least width 4. It is false at every width that is the least width of a
  cycle, and [small-machines.md](small-machines.md) lists cycles 39 to
  192 wires wide. So for copy-flip the descent statement is the wrong
  goal, and no certificate of this kind exists at those widths in any
  class. A statement that could be certified has to say "loses a wire or
  enters a listed cycle".
- **T.** The mean is 4.77 ticks. The worst case is irregular.

## 9. What this says about Sal's question

- Gate counts in unrestricted circuits say nothing here. Restricted
  models do separate things, and three separations are now proved:
  trajectory from certificate (G), finite-state clock hierarchies from
  circuit classes (slowed U), and "almost all inputs" from "all inputs"
  inside AC0 (T).
- The lower bounds that can be proved are all for following the orbit or
  for the canonical certificate. For T they hold for the same reason as
  for the solved machines U and G. So, like the word counts of
  [exhaustion-languages.md](exhaustion-languages.md), they do not
  distinguish Collatz from a machine with a simple proof.
- The place where T might differ is question (c), and there no technique
  applies: an upper bound in any class is a proof of a quantitative
  Collatz conjecture, and a lower bound needs control of which states are
  reachable and alive late in an orbit, which is the digits of
  $3^sx+C$ past the horizon in the sense of
  [hardness-map.md](hardness-map.md).
- `[guess]` Worth doing next, in this order: (1) decide whether U has a
  finite-state or AC0 *descent* certificate at deadline 4N, which would
  be the first non-trivial positive example and needs a proof of the
  $2^{\lceil\log_2N\rceil+1}+1$ pattern; (2) the depth of the
  parity-word map for G, where the linear structure over $\mathbb F_2$
  may give an NC algorithm and a model for T; (3) the same sensitivity
  argument for copy-flip, which needs a substitute for the triangular
  structure.

## Not checked

- The constants in the T half of Theorem 3 and in Theorem 6 were derived
  by hand and not verified numerically.
- Boppana's theorem was read only as quoted in Rossman's abstract.
  Håstad's bound, the Stewart bound, Bernstein's formula, the AC0 result
  for adding O(log N) numbers and the statement that regular languages
  lie in NC1 are from memory. Barrington–Compton–Straubing–Thérien and
  Hesse–Allender–Barrington were confirmed today by title and abstract
  only.
- I did not search for prior work on the circuit complexity of Collatz
  iteration. Lemma 1 and Theorem 7 are elementary and may be known.

## Reproduce

```sh
cd claude-machines/circuits
python3 -B machines.py                 # self-test of the five machines
python3 -B checks.py                   # items 1 to 9, about 3 minutes
python3 -B sensitivity.py 14           # influence table, about 2 minutes
python3 -B descent_time.py 16          # worst-case descent times, about 10 minutes
python3 -B descent_time_fast.py 21     # U and T to width 21, about 10 minutes
gcc -O2 -o sepwidth sepwidth.c
./sepwidth T 14 1 0 9                  # machine, N, deadline factor, added slack, longest prefix
```

Saved outputs: `checks_output.txt`, `sensitivity_14.txt`,
`descent_time_16.txt`, `descent_time_17_21.txt`, `sepwidth_output.txt`.

## Sources read today

- Rossman, [The average sensitivity of bounded-depth formulas](https://arxiv.org/abs/1508.07677), abstract (for Boppana's bound).
- Hesse, Allender, Barrington, [Uniform constant-depth threshold circuits for division and iterated multiplication](https://eccc.weizmann.ac.il/report/2001/033/download), title and abstract.
- Barrington, Compton, Straubing, Thérien, [Regular languages in NC1](https://deepblue.lib.umich.edu/items/82554b91-d105-45dd-ab03-dca505ddc474), abstract.
- [The growth of digital sums of powers of 2](https://arxiv.org/pdf/1605.02839), for its account of Senge–Straus and Stewart.
