# What happens after the known bits run out?

Starting with a positive integer, take one shortcut tick by halving it if it is even, or by applying $(3n+1)/2$ if it is odd. An event means the two lowest bits are both one **before** a tick. This happens exactly when this tick and the next have odd inputs. Count overlapping events, so three successive odds give two.

Here are three different questions about these events.

1. How few suffice for descent on **one input**? [Lean](../lean/CollatzVisitBudget.lean) gives a cutoff slightly above one quarter.
2. Fix any $k$ low bits and vary only $\lfloor\delta k\rfloor$ high bits, for any fixed $\delta>0$. What happens after tick $k$, even long after the high bits have been consumed? For almost all these completions the event frequency is close to one quarter on long intervals while the predicted width remains large. A paper proof below gives a uniform exception bound and a descent deadline.
3. Can a score obtained by scanning the entire binary word certify progress on **every** completion? The same estimate rules out a class of such proofs even with adaptive deadlines approaching $3.818841679\ldots$ times the input width from below. The precise constant is given below.

The distinction matters. If we take the known bits to be the entire original integer, the extension that concerns us is the single choice of all zeros. Even an exponentially small exceptional fraction can contain that choice at every width.

## One input

Extend the map by $T(0)=0$. For $x\ge0$ let $V_x(h)$ count events at clocks $0,\ldots,h-1$ and let $s_x(h)$ count the odd inputs at those clocks. The last event uses the bit at clock $h$. For $x>1$ and **every** positive integer $m$,

$$
V_x(43m)\le 11m\quad\Longrightarrow\quad
T^j x<x\quad\text{for some }1\le j\le43m.
$$

Count adjacent pairs of observations. An odd bit is counted twice except for the endpoints, and each pair contributes at most one plus its event indicator. Thus $2s_x(h)\le h+V_x(h)+1$. The hypothesis gives $s_x(43m)\le27m$ by integer rounding. If the orbit stayed at or above $x\ge63$, each odd numerator would be at most $(190/63)$ times its input. The exact inequality

$$190^{27}<2^{43}63^{27}$$

would put the final value strictly below $x$. Lean checks the small starts separately. See [the pair count](../lean/CollatzParityExclusion.lean), [the product estimate](../lean/CollatzMersenneOddBudget.lean) and [the assembled proof](../lean/CollatzVisitBudget.lean). In particular a least counterexample would have **more than** $11m$ events in every such prefix. For example 27 registers 21 events in its first 43 ticks and first drops at tick 59. Failing one test is harmless.

The proof of `visits_iff_collatz` in the same file shows that requiring **one** such prefix for each $x>1$ is equivalent to Collatz. A drop allows strong induction. Conversely the trivial cycle contributes no events, so once reached, a sufficiently long prefix passes.

The estimate improves the previous sufficient cutoff of $1/5$ to $11/43=0.25581\ldots$. For fair independent parity bits the mean is $1/4$. That benchmark follows for the family below on suitable intervals. We make no randomness assumption about an individual orbit.

## Arbitrary low bits and a short variable extension

Write

$$
L=\log_2 3,\qquad d=1-L/2=0.207518\ldots.
$$

Choose constants $\delta,B,\sigma>0$ and let $k$ grow. Fix **any** $0\le a<2^k$, allowed to depend on $k$. Put $\ell=\lfloor\delta k\rfloor$ and choose $z$ uniformly from $0,\ldots,2^\ell-1$. The starting value is $n=a+2^kz$. The first $k$ ticks have $s=s_a(k)$ odd inputs and the actual state after them is

$$
u_0=T^k n=A+3^s z,\qquad A=T^k a,\qquad 0\le A<3^s.
$$

This is [affine lifting](../lean/CollatzDescent.lean). For the last bound, a strict integer upper bound $U$ changes to a strict upper bound $U/2$ on an even step or $3U/2$ on an odd one. Start with $2^k$. Set $u_t=T^t u_0$ and

$$H_t=\ell+Ls-dt.$$

**Continuation theorem (paper proof).** For every tolerance $\xi>0$, outside a fraction $O(2^{-c k})$ of the extensions for some $c>0$, the following hold **simultaneously** at all integer $0\le t\le Bk$ with $H_t\ge\sigma k$.

$$
\begin{aligned}
|s_{u_0}(t)-t/2|&\le\xi k,\\
|V_{u_0}(t)-t/4|&\le\xi k,\\
|\log_2 u_t-H_t|&\le\xi k.
\end{aligned}
$$

Zero starts are discarded as exceptions. Constants are uniform in $a$ and can depend on the fixed parameters. One may condition on the top bit of $z$ being one at a factor of two in the exception estimate. Subtracting estimates at two times gives the corresponding counts on any intervening interval with twice the error. In particular any interval of length at least a fixed positive multiple of $k$ in this range has frequencies arbitrarily close to the stated ones if the tolerance is chosen sufficiently small.

The proof extends the [balanced-record argument](../paper/balanced-record.tex) from particular Mersenne families to every low word. It also controls the two-bit event and windows **inside the binary representation of the later states**. The latter fact will matter for scores.

### Window lemma

We use the [window lemma and proof](finite-state-ranks.md#window-lemma), based on [Schlickewei's Subspace Theorem in Evertse's notes, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf). For $v=\lfloor\epsilon k\rfloor$ with $0<4\epsilon<\delta$, look at $v$ consecutive binary digits starting at bit $p-v$ of

$$3^M z+C,\qquad 0\le M=O(k).$$

Here $M,C$ are nonnegative integers fixed independently of $z$. If $v\le p\le\ell+LM-3\epsilon k$, each word has probability $O(2^{-v})$. Shorter windows in this range satisfy the same bound with their own length, by extending them to a full window within the range. The proof is ineffective in $k$. No estimate relies on the digits being independent between windows.

### Finding checkpoints on the actual trajectory

Let $i_t=s_{u_0}(t)$, $M_t=s+i_t$, $R_t=\ell+LM_t-t$ and $m_t=3^{i_t}/2^t$. Call $t$ a record if $m_t\le m_j$ for every $0\le j\le t$, including ties. Unrolling the recursion gives

$$
u_t=\frac{3^{M_t}z+3^{i_t}A}{2^t}+E_t,\qquad
E_t=\frac12\sum_{0\le j<t,\,u_j\text{ odd}}\frac{m_t}{m_{j+1}}.
$$

At a record $0\le E_t\le t/2$. Stop at the first time $R_t<\sigma k/2$, if any. For records before stopping and $t\le Bk$, the low $w\le v$ bits of $u_t$ are a window starting at position $t$ of the numerator, plus an integer between zero and $t+1$ modulo $2^w$. Choose $\epsilon$ small enough that $4\epsilon<\min(\delta,\sigma/2)$. The window fits because $R_t\ge\sigma k/2$.

For any set $D$ of length-$w$ parity words we therefore have

$$
\Pr(t\text{ is a record before stopping and its next }w
\text{ parities belong to }D)\ \ll\ k^2 |D|\,2^{-w}.
$$

Indeed, sum the window bound over all possible $i_t$ and integer offsets. Each word specifies exactly one residue by the [parity bijection](../lean/BooleanParity.lean). This is an unconditional upper bound on the intersection, so the multiplier and offset can depend on the full trajectory.

### From checkpoints to all times

Put $g=\lfloor v/4\rfloor$. At a record, absence of a new record during the next $g$ ticks forces more than $g/L$ odd inputs there. Since $1/L>1/2$, this costs an exponentially small fraction of fair words. By the previous estimate and a union over the record times, except on an exponentially small set every time before stopping through $Bk$ is less than $g$ ticks past a record.

Fix a small $\tau>0$. For an interval of $g$ ticks starting $j<g$ after a record, ask that its odd count differ from $g/2$ or its event count from $g/4$ by more than $\tau g$. Use $j+g+1\le v$ bits, leaving the first $j$ bits free. Among fair words the exceptional fraction is exponentially small in $g$. For events split the adjacent pairs into the even and odd starting positions. Within each group the pairs are disjoint, so the indicators are independent Bernoulli variables of mean $1/4$. The elementary exponential tail for a sum of independent bounded variables follows by applying Markov's inequality to the exponential of the centered sum. For each centered Bernoulli variable the exponential moment is $1+O(h^2)$ at small parameter $h$, so a sufficiently small fixed $h$ of either sign suffices. The free preceding bits cancel in the fraction. The sum over records and distances still costs only a polynomial factor.

Partition a prefix into blocks of $g$ and a remainder. Through the first stopping time **inclusive**, as long as $t\le Bk$, both count errors are at most $B\tau k+g$. Only block starts strictly before stopping were needed. Hence

$$|R_t-H_t|\le L(B\tau k+g).$$

Choose $\epsilon$ and $\tau$ sufficiently small that this is less than $\min(\sigma/4,\xi/4)k$ and the two count errors are below $\xi k$. Since $H_t$ decreases, stopping is impossible anywhere in the claimed range.

For height, the most recent record is fewer than $g$ steps back. Each subsequent step multiplies $m$ by at most $3/2$, so $0\le E_t\le (t/2)(3/2)^g<2^v$ for large $k$. The main term lies between $2^{R_t-\gamma k}$ and $2^{R_t}$ whenever $z\ge2^{\ell-\gamma k}$, using $A<3^s$. Excluding the smaller $z$ costs an exponentially small fraction for any fixed $0<\gamma<\min(\delta,\xi/4)$. These bounds give the asserted logarithmic estimate.

### The bits inside the later states

We record a consequence with the error sizes specified for use in [the score argument](#deadlines-for-scores). Choose $\epsilon$ arbitrarily small subject to the preceding restrictions. With the same $v$, take $\tau$ small enough that $|R_t-H_t|<\epsilon k$ in the proof above. This is possible since $L/4<1$. Condition on the top bit of $z$ being one. Consider any $v$-bit window in $u_t$ starting at bit $b\ge v$ and ending just below $b+v\le H_t-5\epsilon k$. It lies in the actual expansion for large $k$.

Outside the exceptional set above, $E_t<2^v$. The chosen word therefore equals the window in the numerator at position $t+b$, or that word plus one modulo $2^v$. Sum over $i_t$ and the two possible carries. The window lemma applies since $b+v\le R_t-3\epsilon k$. Consequently **any** prescribed bad set of words that has exponentially small fair probability is avoided simultaneously in all such windows, with exponentially small exceptions in $z$. The bad set may depend on the window and time if its rate is uniform. There are only polynomially many choices. This argument permits testing all possible starting states of a fixed finite machine. It does not treat the successive windows as independent.

## Descent with arbitrarily few free bits in proportion to the width

Let $c_\ast=(L-1)/d=2.818841679\ldots$. For each $\delta>0$ and $c>c_\ast$, **uniformly in the first $k$ bits**, all but an exponentially small fraction of the $2^{\lfloor\delta k\rfloor}$ finite completions drop below their own starting value by tick $k+\lceil ck\rceil$.

Indeed choose $c_\ast<c'<c$. At $t=\lceil c'k\rceil$, $H_t\le k+\ell-(c'-c_\ast)dk$. If $H_t$ is too small to apply the theorem there, use the last earlier time with $H_t\ge\sigma k$, choosing $0<\sigma<\min(\delta/2,1/2)$. At that time $H_t<\sigma k+d$. In either case the height is below $n$ for small enough tolerance, after discarding the exponentially small fraction with $z<2^{\ell-\gamma k}$ for a sufficiently small $\gamma>0$.

For $0<c<c_\ast$ the low word $a=2^k-1$ gives the reverse conclusion outside an exponentially small exceptional fraction. All $k$ initial steps rise. Throughout the next $\lfloor ck\rfloor$ steps, $H_t\ge k+\ell+(c_\ast-c)dk$. With sufficiently small tolerance the orbit stays above $n$. Thus the constant is sharp on this scale. We make no assertion at equality. This extends the [earlier count over complete parity words](low-bit-block-handoff.md) to arbitrarily small **fixed proportions** of free high bits. For example fixing the bottom $100k$ bits and varying only the next $k$ bits still works as $k$ grows. The conclusion concerns those finite completions. It gives no guarantee for every higher lift or a single specified high word.

### How late can the event test be?

There are arbitrarily large inputs for which **every** positive checkpoint $43m$ through $C$ times the input width fails the $11m$ test, for every fixed

$$
0<C<\frac{43}{11}\left(1+\frac{L}{4d}\right)=11.373190555\ldots.
$$

This can happen even though the input has already dropped below its start much earlier. To prove it, fix the low $k$ bits all one and take $\delta$ small. Use $z$ with its top bit one. The first $k$ ticks give at least $k-1$ events. Apply the theorem up to $t_0=\lfloor(L/d-\zeta)k\rfloor$ additional ticks with a small fixed $\zeta>0$. The predicted height is at least $(d\zeta)k$, so a positive margin remains. Outside an exponentially small exceptional fraction,

$$V_n(k+t)\ge k-1+t/4-\xi k\qquad(0\le t\le t_0).$$

At every positive checkpoint strictly before $k$ every tested pair is odd, so the test fails. Between $k$ and $k+t_0$ the lower bound exceeds $11(k+t)/43$ for small $\xi$, since its margin at the right endpoint divided by $k$ tends to $32/43-(L/d-\zeta)/172-\xi>0$. After that, the absolute count cannot decrease. For sufficiently small $\delta,\zeta,\xi$ the count already accumulated exceeds $(11/43)C(k+\ell)$. The descent theorem above applies to the same sample, so we may also require a drop by tick $4k$.

The number $11.373\ldots$ is a lower bound on necessary waiting time for this **particular sufficient test**. It gives no lower bound of that size on first descent. The test keeps the entire initial rise in its count, even after the orbit has recovered.

### A finite check of the clocks

Take the low 43 bits all one and vary ten more bits. The first 43 odd ticks lead to $3^{43}(z+1)-1$. On 603 of the 1024 rows, the **next** 43 ticks have at most 11 events. The local test guarantees a drop below the value at tick 43 on those rows. On 639 rows a drop below the **original** input occurs by tick 172. These are different tests. The all-zero extension registers just eight events in that second block, yet first drops below the original input at tick 203.

Run this exact check with Python 3. The limit of 203 is only for the example.

```python
def row(z):
    n = (z + 1) * 2**43 - 1
    x = 3**43 * (z + 1) - 1
    visits = 0
    first = None
    for j in range(43, 203):
        if j < 86:
            visits += (x % 4 == 3)
        x = (3*x + 1)//2 if x % 2 else x//2
        if x < n and first is None:
            first = j + 1
    return visits, first

rows = [row(z) for z in range(1024)]
assert rows[0] == (8, 203)
assert sum(v <= 11 for v, t in rows) == 603
assert sum(t is not None and t <= 172 for v, t in rows) == 639
```

## Deadlines for scores

Let $P$ be a bounded-below sum of fixed real transition weights and a final state weight from a fixed deterministic finite machine that reads the entire binary input once, low bit first. Write $w(n)$ for bit length. The [companion proof](finite-state-ranks.md) gives an elementary obstruction for deadlines below half a width and develops the tools for the following stronger result.

**Theorem (paper proof).** Fix $0<C<1+c_\ast=3.818841679\ldots$. There are arbitrarily large $n$ with

$$P(T^j n)\ge P(n)\qquad(1\le j\le Cw(n)).$$

Also, for any $0\le\theta\le11/43$, it is impossible that every sufficiently large $n$ admit a tick $1\le j\le Cw(n)$ with

$$P(T^j n)-P(n)\le\theta j-V_n(j).$$

These are separate conclusions. The rule choosing $j$ can see the entire orbit. The restriction concerns the score and the deadline. Neither conclusion rules out unrestricted waiting times, more general functions of the word, or special hypotheses on the orbit.

### Building an expensive continuation of a cheap word

We give details because the choice of high bits must work **at every candidate stopping time**. In the notation of [Sections 1–3 of the companion proof](finite-state-ranks.md#1-costs-of-random-words), take all reachable states. Let $\lambda\ge0$ be the least mean cost per fair bit in any closed class and $b\ge0$ the cost per bit on the eventual cycle of ones. Write $a_0=\min(b,\lambda)$.

Choose $0<\eta<1$ small and $1<\rho<1+c_\ast$ with $\eta+C(1+\eta)<\rho$. Choose $\delta>0$ small enough that $\eta+C(1+\delta+\eta)<\rho$. Further reductions of $\delta$ are allowed. For any $e>0$ the companion construction supplies a fixed negative rational $y$ of odd denominator with $T^D y=-1$ for a fixed $D$, whose $k$ low bits cost at most $(a_0+e)k+O(1)$. Use these bits for $a$ and choose the $\ell$ high bits as in the continuation theorem. Restrict to top bit one, a probability-$1/2$ event. With $W$ a bound on absolute transition weights,

$$
P(n)\le(a_0+e+W\delta)k+O(1).
$$

We claim that for any fixed $\omega>0$, with probability tending to one as $k$ grows, simultaneously for $\eta k\le j\le\rho k$,

$$
P(T^j n)\ge
\begin{cases}
b(k-j)+\lambda(\ell+Lj)-\omega k & (j<k),\\
\lambda(\ell+Lk-d(j-k))-\omega k & (j\ge k).
\end{cases}
$$

For $j<k$ the state consists of $k-j$ low ones and then the word of $3^{j-O(1)}z+B_j$, by [the exact formula](finite-state-ranks.md#3-the-same-orbit-at-every-possible-stopping-time). The exponent differs from $j$ by a fixed integer. The low ones cost $b(k-j)+O(1)$, even if the run is short. The window lemma lets us test disjoint windows covering all but $O(\epsilon k+1)$ bits of the upper word. For $j\ge k$ the first $k$ parities had $s=k-O(1)$ odds, so the predicted height $H_{j-k}$ is at least

$$[L-d(\rho-1)]k+\ell-O(1)>(1+\delta)k$$

for large $k$. Use the interior windows proved above, again missing at most $O(\epsilon k+1)$ bits. To bound the actual number of missed bits, use $|R_t-H_t|<\epsilon k$ and the top bit condition on $z$, which give $|\log_2 u_t-H_t|\le\epsilon k+O(1)$.

In both cases require a cost of at least $\lambda-e'$ per bit in each tested window from **every** reachable starting state. Under uniform words the probability of failure is exponentially small. Use the independent fixed-length pieces and minimum cost from [Section 1](finite-state-ranks.md#1-costs-of-random-words), applying the same bounded-variable exponential estimate as above to the centered piece costs. This makes the union over all window tests legitimate. The bounds hold regardless of which state the earlier bits supplied. Choose $\epsilon$ and $e'$ sufficiently small relative to $\omega$, using the bounded weights on the untested bits and the bounded final weight. This proves the claim.

### Adaptive choices

Suppose the proposed rule works at every sufficiently large start. Apply it repeatedly until the elapsed time $j$ first reaches $\eta k$. Each preceding start has size at least $n/2^{\eta k}$ and width at most $k+\ell+\eta k$, so $j\le\rho k$. The strict-drop hypothesis would give $P(T^j n)<P(n)$.

If $\lambda>0$, the lower bounds exceed $a_0 k$ by at least

$$
\left[\lambda\min\{(L-1)\eta,\ L-d(\rho-1)-1\}-\omega\right] k.
$$

The minimum is positive. Choose $\delta,e,\omega$ small enough to beat the initial bound. This contradicts strict decrease.

For the event inequality, even $\lambda=0$ is permitted. Summing the inequalities gives an upper bound $\theta j-V_n(j)$ on the change. The first $k$ parities are all odd after the first $D$ ticks, so $V_n(j)\ge\min(j,k)-D-1$. Since $\rho<1+c_\ast<43/11$, the change is at most

$$
-\min\{(1-\theta)\eta,\ 1-\theta\rho\}k+O(1).
$$

The minimum is positive. The lower bounds give a change of at least $-(\omega+e+W\delta)k-O(1)$. Taking these error parameters small gives the contradiction. This argument also covers any fixed $\theta<1/(1+c_\ast)$.

### Strict decrease when the least mean cost is zero

A reachable closed class of mean zero has only zero-cost cycles. Indeed every cycle has nonnegative total cost. The stationary probabilities on that class are positive at every state by strong connectivity. Its edge probabilities give a conserved flow positive on every edge. If any cycle had positive cost one could subtract a positive amount of flow around it, then decompose the remaining nonnegative flow into cycles by repeatedly following positive edges and removing the minimum flow around a cycle. This contradicts zero mean. Thus a fixed low word entering the class gives scores bounded above by a constant $K$ on all its extensions, by deleting cycles. As [Section 1](finite-state-ranks.md#1-costs-of-random-words) shows, there are only finitely many distinct scores at most $K$. Call their number $m$.

Here we need only a height estimate for typical **unrestricted** inputs. For any fixed $F<1/d$ and tolerance $r>0$, a proportion tending to one of the inputs of width $w$ satisfy

$$
|w(T^j n)-(w-dj)|\le r w\qquad(0\le j\le Fw).
$$

Apply the continuation theorem with $k=w$, $a=0$ and $\delta=1$. In this auxiliary family the first $w$ ticks just discard $w$ zeros. The state $u_0=z$ is a uniform sample and conditioning on its top bit makes its width $w$. Now $s=0$ and $H_j=w-dj$, so $1-dF>0$ allows a fixed positive $\sigma$ and the difference between logarithm and width costs at most one. Conditioning on any fixed low prefix costs only a constant factor.

Choose such an input in the cylinder of bounded scores. In units of the original width let $t_i$ be the cumulative time after $i$ adaptive choices. While the height estimate applies,

$$t_{i+1}\le(1-Cd)t_i+C(1+r),\qquad t_0=0.$$

For $r=0$ the upper bound after $m$ choices is $(1-(1-Cd)^m)/d<1/d$ since $0<Cd<1$. Choose $F$ strictly between these two quantities, then $r$ sufficiently small that the bound remains below $F$ and $1-dF-r>0$. Induction keeps every one of the $m$ choices within the tested interval, with widths growing unboundedly as the initial width grows. This requires $m+1$ distinct scores at most $K$, a contradiction.

## Checking the integer proof

From the repository root, with Lean 4.29.0 and its bundled Std library, run the following in a fresh shell. The [Boolean proof guide](boolean-machines.md#checking-in-lean) gives the separate wire-only build.

```sh
set -e
export LEAN_PATH="$(mktemp -d)"
for module in CollatzDescent CollatzRunDescent CollatzMergerSignature \
  CollatzParityExclusion CollatzMersenneOddBudget CollatzVisitBudget
do
  lean +v4.29.0 -o "$LEAN_PATH/$module.olean" "$module.lean"
done
lean +v4.29.0 --stdin <<'LEAN'
import CollatzVisitBudget
open CollatzVisitBudget
#print axioms drop_of_visits
#print axioms least_visits
#print axioms visits_iff_collatz
LEAN
```

## What is still missing

The result about most extensions and the obstruction use the same feature. A long low word can force a substantial rise even when its binary digits look inexpensive to a given finite machine. The high digits then have enough freedom to give typical counts **and** a long wait for recovery. At a single fixed integer that freedom disappears. Neither argument controls the particular carry sequence generated by the all-zero extension. No priority claim is made for these paper arguments.
