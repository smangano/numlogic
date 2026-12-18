# How often must a finite-state Collatz ranking fail?

**The answer is sharp on the exponential scale.** For the first $n$ shortcut ticks on an $n$-bit input, ordinary numerical order already attains the best exponent a fixed synchronous reader can achieve. The reader may choose its own idea of progress and each seed may take a different number of ticks to show progress.

[Lean proves the exact optimum for alignment at the units bit](../mathlib/SmallMachineRankOptimal.lean). Section 4 gives a **written proof for review** when the most significant bits are aligned. The two readers see different columns when their inputs have different lengths. Section 5 relates this result to rankings with working memory.

## 1. What is being optimized?

Use $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs. Fix a cutoff $B\ge0$ and a transitive well-founded strict order $\prec$ on positive integers. Incomparable pairs are allowed. A single finite automaton recognizes $y\prec x$ by reading canonical binary encodings of $x,y$ together. Alignment is fixed. After the shorter input ends its track supplies a blank distinct from both bits.

Let $F_{\prec,B}(n)$ count the $n$-bit positive seeds $x$ satisfying both tests

$$
 T^t x>B\quad(0\le t\le n),\qquad
 T^t x\not\prec x\quad(1\le t\le n).
$$

A failure concerns this finite test. For example, at cutoff 1 the three-bit seed 7 goes to $11,17,26$ in its first three ticks. Numerical order fails the test there, although the orbit later reaches 1. The three-bit seed 5 goes to $8,4,2$ and shows a drop at tick two.

Put

$$
 \lambda=\log_2 3,\quad r=1/\lambda,\quad k_n=\lceil rn\rceil,\quad
 h=-r\log_2 r-(1-r)\log_2(1-r)=0.949955527\ldots
$$

**Lower bound.** For each fixed comparison and cutoff there are integers $C,d,N_0$ such that for every $N\ge N_0$ there is an $n\in[N,N+C]$ with

$$
 \binom n{k_n}\le n^d F_{\prec,B}(n).
$$

**Matching example.** For ordinary numerical order and every $n$,

$$
 F_{<,B}(n)\le5\binom n{k_n}.
$$

Consequently the **minimum** over these comparisons of
$\limsup_{n\to\infty} n^{-1}\log_2(1+F_{\prec,B}(n))$ is $h$. Some orders do worse. The empty comparison at cutoff zero has exponent 1. A bounded band is necessary. A four-state reader putting odd widths below even widths sees a drop from every even width within two ticks. Halving loses a bit, and two successive odd ticks more than double the input. [Lean also checks](../mathlib/SmallMachineRankAdvice.lean) why switching between the two opposite orders according to the current width is unsound. Their union would put 3 below 4 and 4 below 3.

**The benchmark is classical.** [Terras, Theorem 1.17 and equation (12)](https://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3034.pdf#page=4) gives the binomial-tail argument for numerical stopping. [Everett](https://www.sciencedirect.com/science/article/pii/0001870877900871) independently proved density one for finite stopping time. [Lagarias, Theorem D, equations (2.17)–(2.18)](https://web.williams.edu/Mathematics/sjmiller/public_html/355Sp24/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf#page=7) gives the bound $2^{-(1-h)k}$ on the natural density with stopping time above $k$. That density first takes the input range to infinity at fixed $k$. Our finite upper estimate uses the same threshold with the clock equal to the width, and accounts for the additive error directly.

The key extension beyond the [Boolean exhaustion count](boolean-exhaustion.md#4-literal-boolean-reasoning-at-a-fixed-width) is the matching lower bound for **every** fixed comparison in the class. The count does not bound the size of an arbitrary proof of Collatz. It also addresses a different question from the [longest wait for a single seed](low-linear-wait.md).

## 2. Why this entropy?

Write $p_t(x)$ for the number of odd inputs in the first $t$ ticks. Two elementary facts drive both bounds.

* The [parity word](../mathlib/SmallMachineRankParity.lean) of length $t$ determines $x\bmod 2^t$ and conversely. Extending by one bit chooses the next parity because the difference after the prescribed steps is an odd multiplier times the new bit. The same correspondence applies to every prefix.
* Clearing the divisions gives [the affine identity](../lean/SmallMachineRankTail.lean)
  $2^tT^t x=3^{p_t}x+E_t$, with $0\le E_t\le3^{p_t}2^{t-p_t}$. Thus $\lambda p_t-t$ measures the gain in bits from the multiplicative part.

If an $n$-bit seed satisfies $T^n x\ge x$, then $2^n\le 2\cdot3^{p_n}$. Indeed $p_n\ge1$ for such a positive seed and $2^{n-p_n}\le x$. So $p_n\ge k_n-1$. Counting these words gives the [numerical upper bound](../mathlib/SmallMachineRankUpper.lean) by the [binomial tail estimate](../mathlib/SmallMachineRankChoose.lean). Reading the most recent unequal pair from the units end suffices for [a two-state numerical comparison](../lean/SmallMachineRankNumeric.lean). From the high end, a length difference decides first, and for equal lengths the first unequal pair decides. Both are finite-state.

For a lower bound we want the same high density of odd ticks **throughout** a long block. Among words of length $m$ and weight $k_m$, at least $\binom m{k_m}/m$ satisfy

$$
 \lambda p_i-i\ge0\qquad(0\le i\le m).
$$

Indeed rotate a word immediately after a minimum of $m p_i-i k_m$. Every prefix of the rotation lies at or above the line joining its endpoints. Each rotated word costs at most $m$ originals. For example, the length-five word 01111 rotates to 11110, with every prefix above the required slope. [Lean checks this counting argument](../mathlib/SmallMachineRankBallot.lean).

The reader can prefer a larger number. Our task is to turn these parity choices into actual failures while spending only $O(\log n)$ additional bits.

## 3. Units aligned, verified in Lean

### Preserve the reader's decisions

For an input word $w$ define $\mu(w)$ to be the relation on states obtained by pairing $w$ with **some** equal-length second word. Concatenation composes relations, and there are finitely many types. Choose $w$ minimizing the number of types reachable by appending bits. Appending any $v$ can only shrink this set, so it leaves the set unchanged. In particular a further word restores the original type. For $u=w1$ we can therefore arrange

$$
 \mu(uvb)=\mu(u)
$$

for every $v$, with $b$ ending in 1 and of bounded length. Shortest representatives suffice. This [one-sided correction](../mathlib/SmallMachineRankRight.lean) lets the free bits start in a fixed position.

Here is the precise consequence of `right_family`, using the [guard argument](low-linear-wait.md#2-a-pattern-forbidden-above-the-seed) and the [density lemma for the minus map](../mathlib/SmallMachineRankBasin.lean). There is a constant $D$ and a pattern $P=u1^q u$, where $q$ is the state count. For any large $W$ we can fix $V\in[W,W+D]$ and $a=V+|u|$ low bits with value

$$
 X=(\operatorname{value}(u)+1)2^V-c.
$$

The positive offset $c\le D$ reaches 1 within $D$ ticks under the shortcut with $3x-1$. Every choice of additional bits has a high correction of at most $D$ bits producing a canonical seed $x$ for which no lower $y$ can contain $P$ wholly above the width of $x$.

Why is there an exclusion? Start with a minimal seed containing $u1^j u$ for some $j\ge W$. If a lower reply contains $P$ facing blanks, a repeated state in its $q$ ones lets us extend that run to at least $W$. This contradicts minimality. Preserving the seed's type preserves this exclusion because one can lift the guessed paired bits and keep the entire part facing blanks. The offset lemma selects the low end of an equivalent seed, while the correction above keeps its high end flexible.

### Spend a logarithmic number of free bits

Fix a large constant initial time $t_0$. Set aside $L=O(\log N)$ high bits and take $W=16(L+D+t_0+1)$. After the low $a$ bits, prescribe a critical prefix-safe parity word of length $m=N-a$ as in Section 2. This fixes a residue $x_0<2^N$. Consider all extensions $x=x_0+2^N H$ with $0\le H<2^{L+D}$, including all possible corrections.

For the first $V$ ticks these seeds have the parity of $-c$, and so all except at most $D$ of these ticks are odd. Every prefix of the middle word pays for its own divisions. Even allowing only halvings after it, the [gain lemma](../mathlib/SmallMachineRankGain.lean) gives

$$
 3^{p_t(x)}\ge 2^{t+\min(L,\lfloor t/4\rfloor)}
 \quad(t_0\le t\le N+L+D+2t_0).
$$

For a fixed tick $t$ and actual odd count $p$, put $s=3^p2^N$. The affine identity implies

$$
 sH\le 2^tT^t x\le s(H+2).
$$

Here $t\le 2N$ and $3^p\ge2^t$ imply $t-p\le N$. For $b\le\min(L,\lfloor t/4\rfloor)$, group iterates according to their $b$ bits starting at

$$
 g=N+L+D+\lfloor\log_2(3^p)\rfloor-t-b+2\ \ge N+L+D.
$$

The sandwich shows that the quotient by $2^g$ fits in $b$ bits and that a single bin contains at most $2^{L+D-b+3}$ possible $H$. A copy of $P$ found there is genuine even with high zero padding, since $P$ ends in 1. [The bin count](../mathlib/SmallMachineRankBins.lean) uses the actual $p$ and imposes no independence assumption on later parities.

Let $s_0=|P|$, $J=s_0 2^{s_0}$, $L=JK$ and $i=\min(K,\lfloor t/(4J)\rfloor)$. In $b=Ji$ bits the fraction of words avoiding $P$ is at most $2^{-i}$ by testing disjoint slots. Summing the counts over $t$ and at most $t+1$ choices of $p$, the fraction of $2^L$ charged for bad extensions is at most

$$
 2^{D+3}\sum_{t=t_0}^{N+L+D+2t_0}(t+1)2^{-\min(K,\lfloor t/(4J)\rfloor)}.
$$

First make the uncapped geometric tail small by choosing $t_0$, then take $K$ a large enough constant times $\log N$ to handle the capped terms. [The sum is strictly below one](../mathlib/SmallMachineRankGeometric.lean). [Discard the low $L$ bits of every bad $H$](../mathlib/SmallMachineRankCoverage.lean) from the available choices. One residue remains safe for **every** possible high correction. Now choose the correction supplied by the reader.

### Return to time zero

Shift each selected seed forward to the last time $i<t_0$ at which it ranked below its original value, using $i=0$ if none exists. Transitivity and the exclusion give no further drop below the shifted seed throughout its first width-many ticks. The cutoff is safe for large $N$ since a tick loses at most one bit and every later tested value has the extra pattern. The [shift count](../mathlib/SmallMachineRankShiftCount.lean) retains the prescribed parity word from the pair of shift and shifted seed, since $i\le a$.

The resulting widths lie between $N+L-t_0$ and $N+L+D+t_0$. For a requested band starting at $T_*$ choose $L$ from $T_*$ and take $N=T_*+t_0-L$. Pigeonholing the widths costs a constant. The loss in replacing $m$ by the resulting $n$ [is polynomial](../mathlib/SmallMachineRankPolynomial.lean). This proves [the integer lower bound](../mathlib/SmallMachineRankEntropy.lean).

### The rate itself

The final translation to entropy is also checked. For $k=k_n$ the [binomial mass estimate](../mathlib/SmallMachineRankWeights.lean) gives

$$
 (n+1)^{-2}\le\binom nk r^k(1-r)^{n-k}\le1.
$$

The probability of a specified word of that weight has [logarithm $-hn+O(1)$ in base two](../mathlib/SmallMachineRankLogWeight.lean). Absorbing the logarithmic errors gives [`lower_exponent`, `upper_exponent` and `optimal`](../mathlib/SmallMachineRankOptimal.lean). The last theorem says that $h$ is the least achievable upper rate for each cutoff. The integer result [`memory`](../mathlib/SmallMachineRankEntropy.lean) is uniform over any fixed state budget. Even if one selects a different globally sound reader per band, a reader supporting all claimed drops throughout that band must eventually exceed any fixed state budget to beat the exponent.

## 4. Most significant bits aligned

**Written proof for review.** The arithmetic choice of exponent below is [verified in Lean](../mathlib/SmallMachineRankHighPower.lean). The counting and assembly in this section are a separate argument. The low-alignment theorem does not by itself cover this convention.

Here the padding exposes the **low** bits of an iterate. This helps while there are parity choices left to prescribe. The difficulty is what happens when we run out of them.

### A fixed low suffix

Use the same type construction, now reading high bits first. Choose a nonempty word $u$ minimizing the number of types obtained by **prepending** words. Thus for each $v$ some $b$ of bounded length satisfies $\mu(bvu)=\mu(u)$. Choose a $\prec$-minimal word in the nonempty set of canonical words containing $u$ after the leading bit. Write it as $1AuD$. Every seed

$$
 x=1AbvuD
$$

in high-first notation excludes any lower answer containing $u$ wholly in the low padding. Indeed keep the first paired column $(1,1)$, lift the other paired digits to $AuD$ using equality of types, and retain the part of the answer facing blanks. This constructs a lower answer to the minimal seed, still starting in 1 and containing $u$ after its first bit.

The suffix $uD$ fixes $d$ low bits, hence $d$ parities. Let $B_0$ bound the length of $1Ab$. Use $N$ low bits in total, then $K$ free bits $H$, then the correcting prefix of value $c$. In integers these seeds have the form

$$
 x=x_0+2^N(H+2^Kc),\quad
 0\le x_0<2^N,\quad 0\le H<2^K,\quad 1\le c<2^{B_0}.
$$

The $N-d$ bits between the fixed suffix and $H$ may be prescribed by parity. The correction can depend on everything below it. We count bad choices over **all** possible $c$ whenever an argument involves the top bits.

### Order of the constants

Fix large constants $t_0,M$ first, with $t_0\ge20(d+1)$. Put $C_0=B_0+2t_0$. Next choose a sufficiently large multiple $K$ of 100, much larger than $M$ and $C_0$. These quantities stay fixed as $N$ grows. We need the exclusion at all times from $t_0$ to $N+K+C_0$. Later we shift by fewer than $t_0$ ticks as in Section 3.

Take $L$ a multiple of 100 growing as a sufficiently large constant times $\log N$. Split the first $N$ parities as follows.

| Block | Length | Number of odd ticks |
| --- | ---: | ---: |
| Fixed suffix | $d$ | determined by the suffix |
| First biased block | $L$ | $9L/10$ |
| Middle | $m=N-d-2L$ | $\lceil rm\rceil$ |
| Last biased block | $L$ | $9L/10+\Delta$ |

Choose $0\le\Delta<2^{K-1}$ so the total $p$ satisfies

$$
 p\equiv 2^{K-2}\pmod {2^{K-1}},\qquad 3^p=1+2^K z\quad(z\text{ odd}).
$$

For large $N$ this is possible with the final fraction below $0.925$. To see the exact power of two, start at $3^2-1=8$. Each squaring adds exactly one factor of two, and raising an odd base to an odd power preserves the valuation of its difference from 1. The key is the odd factor $z$. For example, $3^4=1+5\cdot16$. Replacing 5 by 1 in a longer residue would be incorrect.

Choose the three free blocks independently and uniformly at their indicated weights, conditioning the middle on the prefix inequality of Section 2.

### Before the high bits take over

We record the elementary probability bounds used here. In a block of length $a$ and fixed weight $k$, with $k/a$ bounded away from zero and one, the law on any $b\le a/2$ specified slots is bounded by a constant times the law of $b$ independent Bernoulli trials of mean $k/a$. Indeed condition independent trials on total $k$. For a prescribed outcome on the slots the likelihood ratio is the mass at the required remaining count divided by the mass at $k$. The numerator is $O(1/\sqrt{a-b})$ and the denominator is $\Omega(1/\sqrt a)$ by the binomial mode formula and Stirling's bounds. Conditioning the middle on the prefix inequality costs at most another factor $m$, only for events involving that block.

For each $s\le L/2$ in the first biased block, the probability of fewer than $0.8s$ odd ticks is at most a constant times $(2^{0.8}\cdot0.55)^s$, by applying Markov's inequality to $2^{-\#\text{odd}}$ under the independent law. The base is less than one. Sum from $s=t_0-d$ onward. Except on an arbitrarily small fraction, all these prefixes have at least $0.8s$ odd ticks.

On this event the gain $\lambda p_t-t$ is at least $t/20$ for $t_0\le t\le d+L/2$. In the second half of the first biased block, at prefix length $s$ there are at least $\max(0.4L,s-0.1L)$ odd ticks. The gain there is at least $(0.4\lambda-0.5)L-d$. The whole first block supplies $(0.9\lambda-1)L-d$. The middle spends none of that gain, and the last block can lose at most $0.1L$ bits. In particular after $d+L/2$ we have at least $L/20$ extra bits for all large $N$, even through the additional $K+C_0$ ticks. This follows from $T^t x\ge 3^{p_t}x/2^t$ and the fact that each further step costs at most one bit.

For $t_0\le t\le N-M$ look for $u$ in the lowest

$$
 b=\min(\lfloor t/20\rfloor,L/20,N-t)
$$

bits of $T^t x$. These lie in the padding of the corrected seed. Their value is determined solely by the next $b$ parity digits starting at tick $t$, by the parity bijection. For independent parities with all the displayed biases, the probability of missing $u$ is at most $A e^{-\alpha b}$ for some $A,\alpha>0$. Indeed, after exposing any number of whole slots of length $|u|$ from the low end, exactly one parity extension realizes the next slot as the reversal of $u$ in low-first notation. Its probability is bounded below by a positive constant. Apply this estimate successively to disjoint slots.

The fixed-weight comparison applies separately in each block hit by this window. Windows within the first biased block have a summable initial bound in $t$ followed by $O(L)$ terms exponentially small in $L$. Those within the last have the same estimate in $N-t$. Their total can be made small by $t_0,M$ and then large $N$. For a window meeting the middle, $t+b>d+L$ and $t<N-L$. Since $b\le L/20$, we have $t>0.95L$, so $b\ge L/25$ for large $N$. Even paying the factor $m$ for conditioning, the sum over such times is $O(Nm e^{-\alpha L/25})=o(1)$ by the choice of $L$. Thus at least a fixed positive fraction of the prescribed parity words work throughout this range. Each word fixes a different $x_0$.

### The last ticks

Fix any surviving $x_0$ and vary $H$ uniformly. For large $N$ we have $L/20\ge K+M$, so all the bits used below lie in the padding. At $t=N-i$ for $0\le i\le M$, varying $H$ adds exactly $2^i3^{p_t}(H+2^K c)$ to $T^t x_0$. Hence the $K$ bits starting at position $i$ are uniform, independently of the correction. The probability of missing $u$ there decays exponentially in $K$.

At time $N$ write $v_0=T^N x_0$. Then

$$
 T^N x=v_0+3^p(H+2^K c).
$$

Its low $K$ bits are uniform. For $0\le j\le0.99K$ the lowest $K/100$ bits at time $N+j$ are uniform as well. Indeed the first $K$ tail parities are jointly uniform, and any contiguous subword determines the corresponding low bits at its own start time. A union bound handles these times. With probability tending to one as $K$ grows the first $K$ tail parities have at most $0.54K$ ones. Therefore for $j\le K+C_0$ their actual count $a$ up to tick $j$ is at most $0.55K$, once $K$ is sufficiently large.

It remains to cover $0.99K\le j\le K+C_0$. Fix $j,a,c$ and count over the whole range of $H$, bounding the number of bad choices having those labels. Set $D'=\min(j,K)$, $e=j-D'$ and $y=T^{N+j}x$. The affine identity and $3^p=1+2^K z$ give, modulo $2^K$,

$$
 2^e y\equiv
 \left\lfloor\frac{3^a(v_0+2^K c)}{2^{D'}}\right\rfloor
   +3^a z\,2^{K-D'}H + E.
$$

Here $E$ is a nonnegative integer bounded by

$$
 1+2^{0.55\lambda K+0.01K}
   +2^{0.55(\lambda-1)K+C_0}<2^{0.92K}
$$

for large $K$. The two contributions are the unshifted $3^aH$ and the affine error of the $j$ tail steps, each divided by $2^{D'}$. The term containing $2^{2K}zc$ vanishes modulo $2^K$ after this division.

Before adding $E$, the top $K/20$ bits of the residue are uniform over the full range of $H$. The multiplier apart from $2^{K-D'}$ is odd and $D'\ge0.99K$. The error can add at most one to this top block, with wraparound. Thus the number of possible bad choices for fixed labels is at most twice the usual pattern-avoidance fraction times $2^K$. The block corresponds to actual bits $[0.95K-e,K-e)$ of $y$ and lies entirely in the padding for large $N$. No uniformity conditional on the actual $a$ or $c$ was used. Summing over $O(K^2 2^{B_0})$ triples still costs a fraction tending to zero as $K$ grows. Consequently each surviving $x_0$ has a good $H$ that works with its eventual correction.

### Count after shifting

Shift to the last earlier drop as in Section 3. The shifted seed has width in $[N+K-t_0,N+K+B_0+t_0]$, and the extra $C_0$ ticks cover both the shift and the change of width. All tested values exceed the fixed cutoff once $N$ is large. Each shifted seed comes from at most $\sum_{i<t_0}2^i$ originals, since each shortcut step has at most two preimages. A positive constant times $\binom m{k_m}/m$ distinct choices remain before this bounded loss. The difference between $m$ and the final width is $O(\log N)$. Taking $N$ equal to the desired left endpoint minus $K$ plus $t_0$ gives the same bounded-band lower bound up to polynomial loss.

## 5. Climbing the proof hierarchy

There are two clocks. One measures how much work the **comparison** can do. The other measures how many orbit steps the **test** gives it to show progress. The next comparison is more expensive to compute. We hold the test horizon fixed when comparing the results.

### A polynomial-time comparison

For each $x$ of width $n$ compute

$$
 L(x)=\min_{\mathrm{lex}}\{(T^j x,j):0\le j\le n\}.
$$

Thus the first coordinate is the smallest value in the window, and the second is the first time it occurs. Order seeds by these pairs. This is one well-founded order, evaluated anew at the width of each input. The [Lean implementation](../mathlib/SmallMachineRankLookahead.lean) scans once and keeps the best pair. The integers have at most $2n$ bits, so ordinary bit arithmetic takes $O(n^2)$ time and $O(n)$ working bits. These resource bounds are a written analysis.

| Seed | Window through its own width | Rank |
| ---: | --- | --- |
| 3 | 3, 5, 8 | $(3,0)$ |
| 5 | 5, 8, 4, 2 | $(2,3)$ |
| 8 | 8, 4, 2, 1, 2 | $(1,3)$ |
| 4 | 4, 2, 1, 2 | $(1,2)$ |

The step from 3 to 5 increases the integer but lowers the rank. The step from 8 to 4 shows why the second coordinate matters.

If some numerical drop occurs within $n$ ticks then $L(Tx)<L(x)$ immediately. The successor has width at least $n-1$, so it can still see the minimizing value, one tick sooner. [Lean verifies this implication](../mathlib/SmallMachineRankLookaheadSupport.lean).

This comparison cannot be implemented by any fixed low-aligned reader. For positive $a,b$,

$$
 L(2^a(2^b-1))=(2^b-1,a),\qquad L(2^a-1)=(2^a-1,0).
$$

Thus the second seed ranks below the first exactly when $a\le b$. The two-track input consists of $a$ copies of $(0,1)$ followed by $b$ copies of $(1,\mathrm{blank})$. A fixed finite automaton cannot compare the two unrestricted lengths. [Lean checks the reduction and the impossibility](../mathlib/SmallMachineRankLookaheadStrict.lean).

### One tick against one tick

Write $G_{\prec,B}(n)$ for the same failure count with the test horizon reduced to one. Both $x$ and $Tx$ must exceed $B$.

* **Fixed low-aligned readers have exponent 1.** For some width in every band of a fixed length, [a positive fraction of seeds](../mathlib/SmallMachineRankLookaheadDensity.lean) give immediate drops for $L$ that the reader misses. The fraction and band length can depend on the reader and the cutoff.
* **The lookahead comparison has exponent $h$.** [Lean bounds its one-tick failure count](../mathlib/SmallMachineRankLookaheadCount.lean) between $\binom n{k_n}/(3^{11}n)$ and $5\binom n{k_n}$ for all sufficiently large widths.

For the first statement fix the low bits and a fixed tick $t$ as in Section 3, with enough surplus for the bin count at that one tick. After the first $a\ge t$ bits prescribe $2a+1$ even ticks, followed by an arbitrary $s$-bit parity word. Choose the top bits so the iterate at $t$ has the forbidden pattern. The eventual halving run sends the orbit below every one of its first $t$ values, since the width can first rise by at most $a$ and then falls by $2a+1$. This drop is within the window of each of the first $t$ starting positions. The lookahead rank drops at every one of their next steps. Transitivity would force the reader to accept the forbidden comparison if it accepted all of them.

There are $2^s$ different choices. For a fixed time of the missed step, its starting seed determines the later $s$ parity bits. Thus at most $t$ choices produce the same missed point. Its width is $s+O(1)$. This proves the fraction claim by pigeonholing. [The construction](../mathlib/SmallMachineRankLookaheadSupport.lean) even allows the reader to declare additional drops wherever it wishes subject to soundness.

For the second statement, failure at one step implies no numerical drop through $n$ ticks, giving the upper bound. Conversely prescribe ten odd ticks followed by any critical prefix-safe word of length $m$, then set bit $m+10$ to 1. This gives width $n=m+11$. The opening factor $(3/2)^{10}>8$ pays even for three final halvings. No iterate falls below the start through $n+2$, covering the windows of both the seed and its successor. The seed's own rank is $(x,0)$ and the successor cannot beat it. Counting the middle words gives the matching lower exponent.

### What happens over a full width of ticks?

**[An exact stopping-time test in Lean](../mathlib/SmallMachineRankLookaheadWindow.lean).** Let $w$ denote binary width. For $x>B$ of width $n$, the lookahead order fails through tick $n$ exactly when

$$
 T^i x\ge x \qquad (1\le i\le n+w(T^n x)).
$$

Indeed, a failure forces $L(x)=(x,0)$ by the immediate-drop lemma. Thus a later window ranks lower precisely when it sees a value strictly below $x$. The right endpoints $j+w(T^j x)$ are nondecreasing because a tick loses at most one bit. The windows for $0\le j\le n$ cover every tick through the last endpoint. Conversely, if all values through that endpoint are at least $x$, the cutoff and all comparisons pass the failure test.

Thus [a failure lasts at least $2n$ numerical ticks](../mathlib/SmallMachineRankLookahead.lean). More generally, if the scan length $b(w)$ is nondecreasing, never exceeds $w$ and grows by at most one per added bit, [the exact last endpoint](../mathlib/SmallMachineRankLookaheadWindow.lean) becomes $n+b(w(T^n x))$.

### How much lookahead is necessary?

Let $b(w)$ be a nonnegative integer. At each new value of width $w$ recompute the minimum through $b(w)$ ticks, breaking ties by earliest occurrence. Call this order $L_b$. The outside test still allows exactly $n$ comparisons with the original seed. Here are three different questions.

| Question about the $n$-tick test | Answer for the plus map | Status |
|---|---|---|
| Can $b(n)=o(n)$ lower the failure exponent? | No. The exponent is $h$ at every sufficiently large width up to any fixed error. | [Lean, unconditional](../mathlib/SmallMachineRankWindowLimit.lean) |
| How often must a successful scan use a linear budget? | Somewhere in each sufficiently late interval $[n,2n]$. For nondecreasing budgets, at every sufficiently large width. | [Lean, unconditional](../mathlib/SmallMachineRankWindowLimit.lean) |
| Can one linear budget beat the finite-state optimum? | $b(n)=\lceil341n/659\rceil$ suffices **if the external stopping-time estimate holds**. | [Lean, explicit premise](../mathlib/SmallMachineRankScanRate.lean) |

This concerns the number of forward iterates used by this specific minimum comparison. Other ways of processing bits or using a simulated trajectory need separate arguments.

**[A stronger quantitative bound](scan-entropy.md).** With a budget at most $\beta w+O(1)$, $0\le\beta<1-\log_3 2$, the lower limit of the failure exponent is at least $H_2((\log_3 2)/(1-\beta))$. For example [Lean proves](../mathlib/SmallMachineRankScanCurve.lean) that one tick per ten bits, rounded up, leaves more than $2^{0.88n}-1$ failures for every sufficiently large $n$. The proof controls intermediate widths by concatenating many independently chosen parity blocks. The elementary estimate below explains the starting point.

**Why the first row holds.** Let $A_n(K)$ count $n$-bit seeds above the fixed cutoff with no numerical drop below their starting value through tick $K$. For $K=n+t$ choose

$$
 m=n-1,\qquad k=\lceil K/\log_2 3\rceil.
$$

Use the $m$ low input bits to prescribe a parity word with $k$ odd ticks. Choose a rotation for which every prefix of length $j$ with $q_j$ odd ticks satisfies $3^{q_j}\ge2^j$. The rotation argument in Section 2 supplies at least $\binom m k/m$ such words when $k\le m$. Setting the unused top input bit to 1 makes the seed exactly $n$ bits long without changing these parities.

Every prescribed prefix keeps the integer at or above its start. At tick $m$ the product already includes $3^k\ge2^K$. Even if every remaining tick halves the value, the orbit stays above or at the start through $K$. No prediction about those last bits is needed.

For example, take $n=12$, $t=2$. Then $m=11$, $k=9$ and $3^9=19683>16384=2^{14}$. The seed 2139 has the first eleven branch choices `11011101111`, with 1 meaning odd. Its value at tick 11 is 20573. Three more steps cannot bring it below $20573/8>2139$. The bound guarantees at least $\binom{11}{9}/11=5$ distinct such seeds at cutoff 1.

[The finite count in Lean](../mathlib/SmallMachineRankSublinear.lean) compares neighboring binomial coefficients. Writing $k_n=\lceil n/\log_2 3\rceil$, it yields

$$
 \binom n{k_n}\le 3^{t+2} n\,A_n(n+t)
 \qquad (8t+17\le n,\ w(B)<n).
$$

Thus adding $t$ numerical tests costs at most $t\log_2 3+O(\log n)$ bits in the lower bound on the logarithm of the count. If $t=o(n)$ this leaves the exponent unchanged.

**Why recomputing the window does not evade the bound.** Put $M_n=\max_{n\le w\le2n} b(w)$. During its first $n$ ticks a numerical survivor keeps at least $n$ bits and gains at most one bit per tick. A seed that survives $n+M_n$ ticks therefore survives every comparison. Conversely, once $b(n)\le n$, a failure implies numerical survival through $n$. Hence

$$
 A_n(n+M_n)\le F_{L_b,B}(n)\le A_n(n).
$$

If $b(w)=o(w)$ then $M_n=o(n)$ even when the budgets oscillate. This proves the matching exponent. More quantitatively, suppose $\log_2(1+F_{L_b,B}(n))\le n(h-\varepsilon)$ eventually for some fixed $\varepsilon>0$. Set $c=\min(1/16,\varepsilon\log 2/(2\log 3))$. [Lean proves](../mathlib/SmallMachineRankWindowLimit.lean) that every sufficiently late $[n,2n]$ contains a $w$ with $b(w)\ge cw/2$. For nondecreasing $b$ it gives $b(n)\ge cn/3$ eventually.

### Can adaptive scans concentrate the work on a few inputs?

Allow the whole bit pattern of $y$ to determine the scan length $d(y)$. Many starting values can merge at $y$ and share one long scan. How much does that help?

The [stronger adaptive bound](scan-entropy.md#what-if-the-scan-reads-the-whole-input-before-choosing-its-length) relates the required number of long scans to their length and localizes the widths on which they must occur. The following version uses the earlier, simpler count.

**[Lean theorem, independent of Nashida](../mathlib/SmallMachineRankTargets.lean).** Suppose a comparison $Q$ has a fixed improvement over $h$. In other words, for some $\varepsilon>0$ and all sufficiently large $n$,

$$
 \log_2(1+F_{Q,B}(n))\le n(h-\varepsilon).
$$

For **every** $0<s<h$ there is a constant $c>0$ so that, for each sufficiently large $n$, there are at least $2^{sn}$ **distinct values** $y$ with the following properties.

* Some $n$-bit seed $x>B$ reaches $y$ in one to $n$ ticks, and $Q$ ranks $y$ below $x$.
* Starting from $y$, the next $\lfloor cn\rfloor$ ticks all remain at or above the **original** $x$, including time zero.
* The width of $y$ lies between $n$ and $2n$.

The constants can depend on the saving and on $s$. For instance, $s=0.94$ is permitted. The comparison can be any relation. Neither its implementation nor well-foundedness is used in `many_targets`. The theorem applies whenever the stated saving holds. It leaves open which inexpensive comparisons achieve one.

**Consequence for adaptive scans.** For an earliest-minimum comparison, accepting $y$ as progress from $x$ requires a value below $x$ somewhere in the scan from $y$. Indeed, the rank of $x$ is at most $(x,0)$ and even a tie at $(x,0)$ cannot count as progress. Thus $d(y)>\lfloor cn\rfloor$ for all the values above. Since $w(y)\le2n$, the scan length exceeds $(c/2)w(y)$. This is `adaptive_cost`. The more general `many_costly` applies whenever a comparison promises such a numerical witness.

**How many seeds can share one value?** Fix an $n$-bit $x$ that has stayed at or above its start. Let $y=T^i x$ with $i\le n$ and let $k$ be the number of odd ticks before reaching $y$. [Lean checks](../mathlib/SmallMachineRankSurvivorFibers.lean) that

$$
 3^k x\ \le\ 2^i y\ \le\ 3^k(x+i).
$$

To see the upper bound, write $2^i y=3^k x+E_i$. An even tick leaves $E_i$ unchanged. An odd tick replaces it by $3E_i+2^i$. Assuming $E_i\le3^k i$, survival gives $2^i x\le 3^k(x+i)\le3^{k+1}x$, since $i\le n\le x$. Thus $2^i\le3^{k+1}$, enough for the next induction step.

For fixed $n,i,y$, the odd count $k$ is **unique** among these seeds. The intervals $3^k[2^{n-1},2^n-1+i]$ are disjoint because $2^n-1+i<3\cdot2^{n-1}$. Once $k$ is known, $x$ is within $i$ of the integer $\lfloor2^iy/3^k\rfloor$ on its lower side. At most $i+1$ seeds qualify.

For example, $27\to41\to62\to31\to47\to71$ stays above 27. Given just $n=5$, $i=5$ and $y=71$, the number $2^5\cdot71=2272$ fits only the interval for $k=4$. The inverse estimate is $\lfloor2272/81\rfloor=28$, so the only candidates are 23 through 28. Direct iteration leaves just 27.

**Counting the distinct accepted values.** Let $Y$ be all values credited as progress in the first $n$ ticks from seeds counted by $A_n(n+t)$. Any such seed either fails the comparison or visits $Y$. Summing over all possible visit times gives the exact finite inequality

$$
 A_n(n+t)\le F_{Q,B}(n)+(n+1)^2 |Y|.
$$

The time of the visit and the small correction to the inverse estimate are enough to recover the seed. The resulting polynomial factor costs only $O(\log n)$ bits. The earlier lower bound on $A_n(n+t)$ loses at most $t\log_2 3+O(\log n)$ bits relative to $hn$. Choose $t=\lfloor cn\rfloor$ with $c$ small enough that both the assumed saving $\varepsilon$ and the margin $h-s$ exceed $c\log_2 3$. This gives the claimed count.

**Scope and prior work.** [Applegate and Lagarias, Theorem 1.1](https://websites.umich.edu/lagarias/doc/applegateI.pdf#page=3) study unrestricted predecessor trees. [Rees, Lemma 3.5](https://arxiv.org/pdf/2404.12279#page=15) and [rStation 28, around equation (26)](https://rstation.ai/problems/collatz/papers/28) already exploit affine offsets to limit mergers under other prefix constraints. Here the conditions are exact input width and ordinary numerical survival, and the application concerns arbitrary comparisons. We use no stopping-time estimate in this argument.

There can be exponentially many such values and still be a vanishing fraction of all integers in the width range. The bound concerns how far away a numerical witness lies. It leaves open the cost of finding or proving that witness by a shortcut, the average computational cost and the length of a proof of convergence.

### How a linear scan could improve the exponent

**Conditional on Nashida's numerical stopping-time bound.** The [posted r6 statement `CollatzND.m1_sigma`](https://github.com/harappa/collatz-terras-bound-improvement/blob/master/README.md#main-results-in-lean) would supply, for each $1/2<\alpha\le0.659$, some $\varepsilon>0$ such that for all sufficiently large $K$,

$$
 \#\{1\le x\le\lfloor 2^{\alpha K}\rfloor:
          T^j x\ge x\ (1\le j\le K)\}
 \le 2^{(\alpha h-\varepsilon)K}.
$$

This is precisely the premise `Stopping.Estimate`. The [transfer proof](../mathlib/SmallMachineRankStopping.lean) identifies both maps, both entropy formulas and the interval endpoints. The seed 1 survives forever in this numerical test. For $n\ge2$ it is outside the $n$-bit interval, so it even pays for the extra 1 inside the logarithm defining the score.

Take $\alpha=659/1000$ and $K=\lceil n/\alpha\rceil$. Then

$$
 K=n+\lceil341n/659\rceil.
$$

A failed comparison with this scan length reaches at least $K$ numerical tests since the last iterate still has at least $n$ bits. Every $n$-bit seed fits under $2^{\alpha K}$. The [resulting upper exponent](../mathlib/SmallMachineRankScanRate.lean) is $h-\varepsilon/\alpha<h$. No fixed low-aligned synchronous comparison attains that rate. For each such competitor there is even a linear gap in the logarithms of the counts at some width in every sufficiently late bounded band.

The choice $341/659\approx0.51745$ comes from the range of the external theorem. The smallest sufficient linear fraction remains open. The [hypotheses and explicit constants](statistical-literature.md#4-a-conditional-answer-for-actual-survivors-of-the-plus-map) distinguish the earlier result from a later, stronger reading of another theorem. No independent Lean proof of the stopping-time estimate is part of this project.

### Direct checks on short inputs

[The enumeration](../paper/check-lookahead-clock.py) checks direct rank comparisons against the endpoint formula through width 12 for both signs and three budgets. These are the counts for $3x+1$ at cutoff 1.

| Width | No scan | $\lfloor\sqrt w\rfloor$ | $\lceil341w/659\rceil$ | $w$ |
|---:|---:|---:|---:|---:|
| 8 | 10 | 10 | 6 | 5 |
| 12 | 114 | 76 | 48 | 29 |
| 16 | 1,056 | 843 | 484 | 248 |
| 20 | 13,680 | 8,973 | 5,018 | 2,354 |

A square-root scan can remove many failures at a given width even though its exponent stays exactly $h$. This is one reason to distinguish an improvement in small examples from a change in exponential rate.

An earlier [interval-compression manuscript, §8.2](https://rstation.ai/problems/collatz/papers/28) claims an improvement for the count of positive seeds up to $2^n$ that do not fall strictly below half their start by $n+\lfloor n/8\rfloor$. [That would also suffice for the full scan](../mathlib/SmallMachineRankLookahead.lean). The proofs above use no such estimate.

Allowing exponential time in linear working space gives a [different, unconditional written separation](ranking-markers.md) on the $n$-tick test. Its upper exponent is about $0.75652$. A rank that drops almost everywhere can jump back up on the surviving seeds, and an escaping orbit could keep visiting them. A useful next question is whether a second sound comparison can control the transitions **between** these exceptions.

## Reproduction and scope

Run `python3 -B experiments/SmallMachineRankAudit.py --mathlib /path/to/mathlib4` with [Lean and Mathlib 4.29.0](five-state-progress.md#reproduce). The benchmark uses the shortcut map on positive integers. Recognizing a binary relation on two aligned words differs from computing a real-valued digit score. For a related obstruction for digit scores see the [abstract and results of rStation 208](https://rstation.ai/problems/collatz/papers/208). The [older stopping-time literature](https://arxiv.org/abs/1504.00212) studies residue classes for numerical descent. No priority claim is intended.
