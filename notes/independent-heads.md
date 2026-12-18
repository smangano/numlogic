# When two binary readers can move independently

*Research note, 17 December 2026. The fixed-horizon obstruction and the quantitative count are [verified in Lean](../paper/heads434/Barrier.lean). Section 7 explains how the formal proof obtains the estimates used below.*

## Question and result

Can **one rank** certify progress within a fixed number of steps if a finite device can compare the ranks of two inputs? A strict rank comparison is transitive. If $z$ ranks below $y$ and $y$ below $x$, then $z$ ranks below $x$. This requirement is essential to the result.

Suppose a device compares two positive integers written in binary. It has finitely many states and a head on each word. At each step it consumes the next bit on either tape or both. It may guess a path, but it accepts only if some path finishes both words in an accepting state. Either head can get arbitrarily far ahead. This is the standard one-way **rational relation** model. We use canonical numerals and read both in the same direction. The Lean statement uses low bits first. The usual reversal of accepting paths shows that reversing both tapes preserves the class. The model has no rewinding or extra work tape.

Write $y\prec x$ when the device accepts $(x,y)$. We require transitivity and well-foundedness on the positive integers. In particular, no infinite chain $x_0\succ x_1\succ\cdots$ is possible. We do not require any two numbers to be comparable.

The shortcut Collatz map $T$ halves an even number and sends an odd number to $(3x+1)/2$. A **miss** for horizon $r\ge1$ and cutoff $B\ge0$ is a seed $x$ satisfying both

$$
T^i x>B \quad(0\le i\le r),\qquad
T^i x\not\prec x \quad(1\le i\le r).
$$

**Theorem.** For every such reader, every fixed $r,B$ and every $\eta>0$, there are at least $X^{1-\eta}$ distinct misses up to $X$ for all sufficiently large integer cutoffs $X$.

Thus no single rank with a rational strict comparison guarantees a drop within a fixed number of ticks. The threshold $X_0$ may depend on the reader, $r$, $B$ and $\eta$. The proof supplies no explicit bound for it. The count has logarithmic exponent one and allows the fraction of misses to tend to zero. A specified growing horizon, heads reading in opposite directions and finite unions of comparisons are outside the theorem. It gives no conclusion about whether a missed seed reaches 1.

**Why require transitivity?** On positive integers let $R(x,y)$ mean $x>1$ and $y=T(x)$. A finite reader can check this by division by two or by checking $2y=3x+1$ with a bounded carry. It covers every first step above 1. It fails transitivity, as $4\to2\to1$ shows. It is well-founded exactly when every positive orbit reaches 1. Consequently, deleting transitivity and asking for even one miss for every well-founded rational relation at $r=B=1$ would amount to asserting Collatz is false. Conversely, fix a well-founded relation and an orbit avoiding 1. That relation must miss some step of the orbit or it would admit an infinite descending chain. The missed step may depend on the relation.

The new step in the argument is to change **what is measured**. The reader may compare numbers in ways a single numerical ranking cannot express. But if $y\prec x$, every number at or below $y$ also lies below $x$. We extract a numerical quantity from that inclusion. It only needs to be nonincreasing. The arithmetic will force an increase over a longer interval.

As an example, consider ranking by the number of ones. Independent heads can match successive ones and check that the first word has at least one left. Below $x=7$ are infinitely many numbers, including all powers of two. Their lengths are unbounded, yet their numbers of ones never exceed two. We will obtain a comparable bound for an arbitrary reader by choosing the right binary pattern.

### What two ranks can cover

*The following boundary example is a hand argument, separate from the Lean theorem.*

Let $v_2(n)$ count the trailing zeros of a positive integer. Give $x$ the color

$$
C(x)=\big(v_2(x)\bmod 2,\ v_2(x+1)\bmod 2\big).
$$

For even $x$ the first valuation drops by one. For odd $x$ the second drops by one because $T(x)+1=3(x+1)/2$. Thus every step changes color. Rank the colors lexicographically and also in the reverse order. Both ranks have finite range and finite-state comparisons. At least one drops at every step. Along $3\to5\to8\to4$, however, the endpoints both have color $(0,0)$. Neither rank detects a drop from 3 to 4.

In fact, **for each fixed $r$** there are two such ranks covering every distinct pair $(x,T^d x)$ with $1\le d\le r$. For each of the finitely many parity words of length $d$, write its affine rule as $2^d y=3^s x+c$ and set $L(n)=(3^s-2^d)n+c$. Include one coordinate $v_2(|L(n)|)\bmod(r+1)$ in the color for each word, using a special symbol for zero. On the actual word we have

$$
L(x)=2^d(y-x),\qquad 2^d L(y)=3^s L(x).
$$

If $x\ne y$, this coordinate drops by $d$ before taking the remainder, so the colors differ. This is a [regular coloring](https://arxiv.org/abs/2305.08727). Each coordinate needs only finite memory. Starting with carry $c$, for each low-first bit $b$ form $t=\mathrm{carry}+(3^s-2^d)b$, output $t\bmod 2$ and keep $\lfloor t/2\rfloor$. The signed carry stays bounded by $\max(c,|3^s-2^d|+1)$. Count zeros up to the first one modulo $r+1$. If no one appeared, the final carry determines the remaining zeros or the special symbol. Again use opposite orders on the colors.

The two endpoints of every such pair differ when $x>3^r-2^r$. Indeed $0\le c\le 3^d-2^d$ by induction, since appending a step leaves $c$ unchanged or replaces it by $3c+2^d$. A return requires $(2^d-3^s)x=c$ with a nonzero integer coefficient.

The [transition-invariant theorem of Podelski and Rybalchenko](https://lics.siglog.org/2004/PodelskiRybalchenko-TransitionInvariant.html) requires one fixed finite union of well-founded relations to cover **all** forward pairs of the process stopped at 1. Our construction depends on $r$. Even the chain $2^r,2^{r-1},\ldots,1$ needs $r+1$ distinct colors to distinguish all its pairs. For **transitive** well-founded rational comparisons, the [finite-family theorem](finite-ranking-cover.md) now rules out coverage at all depths. The question for nontransitive independent-head components remains open here.

## 1. A single pattern for the whole reader

Let $D_x=\{x\}\cup\{y:y\prec x\}$. Add an equality branch and filter the second tape to end in one in low-first order. This gives a reader presenting exactly $D_x$ on a positive input. For a nonempty binary word $p$, write $P_p(y)$ for the largest number of pairwise disjoint occurrences of $p$ in the binary name of $y$. A *factor* is a contiguous substring.

For each pair of states and each first-tape label in $\{\epsilon,0,1\}$, consider **all paths** connecting these states with exactly that first-tape word. If their second-tape words omit some factor, select one such missing factor. Concatenate all the selections and one extra bit to make $p$. There are only finitely many path types, even when the individual path sets are infinite.

Call a section $D_x$ *rich* if every finite binary word occurs in some member, allowing the member to depend on the word. Then

$$
\sup_{y\in D_x}P_p(y) < \infty
\quad\Longleftrightarrow\quad D_x\ \text{is not rich}.
$$

To see this, split a successful run on an $n$-bit input into $n$ paths reading one input bit each. Include all intervening output-only moves in the pieces. At most $n-1$ disjoint copies can straddle the cuts. If the output contains more than $n$ disjoint copies, one lies inside a single piece. That path type could not have contributed a missing factor to $p$. We can therefore replace that piece, keeping endpoints and input fixed, to include any requested factor. The whole path still accepts. Conversely, richness gives outputs containing $p^k$ for every $k$.

Let $G$ consist of the positive inputs where the supremum is finite and let $L(x)$ be the maximum there. Three facts follow.

1. On $G$, $P_p(x)\le L(x)\le |\operatorname{bin}(x)|$.
2. If $x\in G$ and $y\prec x$, then $y\in G$ and $L(y)\le L(x)$ by transitivity.
3. The names in $G$ contain every finite factor. If all inputs are in $G$, this is immediate. Otherwise take a minimal $x$ outside $G$ by well-foundedness. Its section is rich and every strict predecessor belongs to $G$. Request a factor extended to be longer than the name of $x$. This forces a strict predecessor to supply it.

The third fact survives switching to high-first order and deleting the leading one. Reverse the requested factor as needed and add an extra digit on the high side before making the request.

### Why a single finite table suffices

Form a product of the reader with a finite control that can skip output bits or guess the start of a copy of $p$, earn one point and insist on finishing that copy before starting another or accepting. For a fixed input the attainable scores are precisely the attainable packing sizes over its section.

An unbounded score on this input is equivalent to the existence of a successful run visiting a state with a positive-score loop reading no input. Such a loop can be repeated. Conversely, in the absence of such loops, repeated-state portions within a run of output-only moves cost zero and can be deleted. With $q$ product states, a segment of a successful run on a bounded section reading just one input bit and arbitrary surrounding output earns less than $2q$. A final output-only run earns less than $q$.

This proves two finite-state statements. First, $G$ is regular. Track both the states reachable with the input so far and those reachable via a state with a productive input-silent loop. Include all possible output-only moves at each cut. The second set must avoid accepting states at the end. Second, make a one-tape table by allowing all the above bounded scores for each state pair and input bit, and for each final path. The score of a word is the maximum sum of weights on a successful path. This is a **max-plus** reader, with missing edges allowed. The table gives $L$ exactly on $G$. It is finite on every positive word because the diagonal with all copies skipped supplies a zero-score path even outside $G$.

[The Lean reduction](../lean/SmallMachineRankHeadReduction.lean) proves these conclusions for any well-founded rational relation. Only the monotonicity step uses transitivity. In the rest of this note read high bit first, reverse the pattern as well, and write $\operatorname{bin}'$ for the digits after the leading one. Reverse the weighted paths if necessary and incorporate the first bit into the initial weights. All remaining words, including the empty word, represent positive integers. Take maxima over parallel edges. Reverse and determinize the automaton for $G$ when changing reading direction, then absorb the leading one into its initial state. It can be tracked in a disjoint deterministic component with zero transition weights and no permitted exit. It changes no score. The set of reachable states now determines membership in $G$.

## 2. Growth estimates used from prior work

The inputs here come from Hiroyuki Nashida's [arctic matrix paper](https://doi.org/10.5281/zenodo.23147025) and [Lean source, revision r5](https://github.com/harappa/collatz-arctic-interpretation-barriers/tree/de961be6671b2084ae0189a3572b674c60788456/CollatzProof/Arctic). The presentation follows the transfer argument in [lyapunov_weaver, Sections 3–7, rStation 53](https://rstation.ai/problems/collatz/papers/53). We use intermediate estimates. The final obstruction to strictly decreasing numerical scores would not suffice, since $L$ can stay constant along a strict comparison.

Only the two digit matrices are used. Any additional letters of the rewriting alphabet may have all entries missing. Here are the interfaces, including the dependencies that matter for this application. In the one-tape reader let $X\cdot w$ be the states reachable from a set $X$ by reading $w$, ignoring finite weights. These *supports* form a finite deterministic graph. A recurrent support lies in a closed strongly connected component.

* **Steering.** There is a word $w_0$ taking any support into a recurrent component, and an aligning word $w_*$. For each recurrent $X$ there are $P\ge1$ and $\rho>0$ such that for every word $v$ and all sufficiently large $F$ with $F+|v|\equiv0\pmod P$, at least a fraction $\rho$ of $F$-bit words $\gamma$ satisfy
  $X\cdot\gamma v w_*=X\cdot w_*$. The threshold is independent of $v$. This is `Dfa.start_count` with the intervening fixed word empty, in the file [CoreStart.lean](https://github.com/harappa/collatz-arctic-interpretation-barriers/blob/de961be6671b2084ae0189a3572b674c60788456/CollatzProof/Arctic/CoreStart.lean).
* **Visible rates.** Fix a nonempty marker $u_*$ representing an idempotent in the minimal ideal of the finite Boolean transition monoid. To obtain one, append a digit to any representative in that ideal and take a positive idempotent power. For words ending in $w_*u_*z$, the support $X$ before $w_*$ and the suffix $z$ determine a nonnegative rate $\alpha(X,z)$. It depends on $X$ only through $X\cdot w_*$. There are finitely many rates even as $z$ varies. In [Config.lean](https://github.com/harappa/collatz-arctic-interpretation-barriers/blob/de961be6671b2084ae0189a3572b674c60788456/CollatzProof/Arctic/Config.lean) this is `alphaZ` on the classes hit by $X\cdot w_*$. It takes the maximum component rate of a hit class lying below a hit class from which $z$ allows a final exit, using zero for the empty set. Only Boolean reachability through $z$ matters.
* **Upper estimate.** For fixed $z$ and arbitrarily small $\epsilon>0$, the score of a sufficiently long word of length $N$ with that ending is at most $(\alpha(X,z)+C_1\epsilon)N+O(1)$ if it has the required partition. This means at most $\epsilon^{-2}$ intervals of length at most $\epsilon N$, exceptional intervals of total length at most $\epsilon N$, and on each other interval a fixed window length $J$ with overlapping window frequencies within $\delta$ of uniform in total variation. The estimate supplies $J,\delta>0$ for the chosen tolerance. The exact bound uses $N-|z|$ and requires $N\le2(N-|z|)$, automatic here for large $N$. See Lemma 6.5 and `CoreUpperApp.lean`, `upper_value`.
* **Lower estimate.** Fix words $y,z$ with $y$ ending in $u_*$, and a constant bound on the lengths of $g_0,g_1$. Consider a finite uniform sample of words $g_0 B_1 g_1 B_2 y z$. Suppose the two blocks $B_i$ have fixed lengths tending to infinity and marginal total variation distances $\delta_i$ from uniform. For any $\epsilon>0$, outside a fraction at most $\delta_1+\delta_2+\epsilon$, the score is at least $(\alpha-\epsilon)N-O(1)$, using the actual visible rate at the indicated marker. The two blocks may depend on the same random bits. The short words may vary. We will always arrange that $y$ ends in $w_*u_*$. See Lemma 6.6, Corollary B.4 and `CoreLowerApp.lean`, `lower_value`.

The named lemmas and the expanding block estimate below are exposed in [Paper3.lean](https://github.com/harappa/collatz-arctic-interpretation-barriers/blob/de961be6671b2084ae0189a3572b674c60788456/CollatzProof/Arctic/Paper3.lean). The original finite reduction uses Lean 4.29.0. The full proof recompiles it with Lean 4.34.1, imports Nashida’s results and proves the application in the same Lean environment.

## 3. Choosing the rate and the expanding part of the orbit

Minimize $\alpha(X,z)$ over **all reachable recurrent supports** $X$ and finite suffixes $z$ for which reading $w_*u_*z$ from $X$ ends in $G$. This condition is well defined because the support tracks $G$. There is a candidate. By Section 1 a word in $G$ has $w_0 w_*u_*$ somewhere below its leading one. The support just after $w_0$ is recurrent, and the remaining digits after the marker supply $z$. Finiteness of the rate set gives an attained minimum $\alpha$. Fix a minimizing pair $X_*,z_*$.

Choose a fixed positive header $\tau$ with $\operatorname{bin}'(\tau)$ taking the initial support to $X_*$. Let $K$ be its full binary length. Write $a$ for the length of $w_*u_*z_*$ and $c$ for its unsigned value, retaining all $a$ places even if it starts with zero. This will be the low end of the seed.

### Finite words with expansion and typical binary digits

For every large block count $b$ we need a prescribed parity word of length $S$ with $s$ odd ticks, and its unique input residue $u$ modulo $2^S$. It should satisfy

$$
S/b\longrightarrow10.1,\qquad s/b\longrightarrow6.4,\qquad
s\log_2 3-S\ge 0.02b,
$$

and the $S$-bit spelling of $u$ should have asymptotically uniform frequencies of every fixed binary window on every interval of length at least $\lambda b$, for each fixed $\lambda>0$. The last condition is uniform over the locations of the intervals.

Use Nashida's Theorem B.8 (`HTerrasWin` in [CoreHyp.lean](https://github.com/harappa/collatz-arctic-interpretation-barriers/blob/de961be6671b2084ae0189a3572b674c60788456/CollatzProof/Arctic/CoreHyp.lean)) with empty prescribed prefix. Choose $b$ independent parity blocks `10110110` and `10110110110` with probabilities $0.3$ and $0.7$. The respective lengths and odd counts are $(8,5)$ and $(11,7)$. The law of large numbers gives the displayed limits in probability, and $6.4\log_2 3-10.1>0.043$.

For completeness, B.8 controls one interval of **block indices** at a time. For fixed $M$, cut at $\lfloor ib/M\rfloor$ for $0\le i\le M$. Each cell has at least $b/(2M)$ blocks for large $b$. Apply B.8 to each cell and each required window length, with the failure tolerances divided among these finitely many tests. Include a tolerance for the two block averages. The intersection has positive probability for every sufficiently large $b$. Any bit interval loses at most $22b/M+O(1)$ bits at the two ends when shortened to whole cells. For a window of length $J$, at most $O(MJ)$ windows meet a cell boundary. Taking $M$ large gives the required control on intervals of length $\lambda b$. More formally, for each integer $n$ impose the first $n$ window lengths, interval lengths at least $b/n$ and error $1/n$, using a sufficiently fine fixed grid. Increase the thresholds in $b$ strictly and choose a word meeting the latest applicable test. This yields a choice for every large $b$, without requiring different choices to be nested.

### Joining the low suffix to those digits

Let $s_0$ count odd ticks from $c$ in the first $a$ steps. The lift identity gives

$$
T^a(c+2^a h)=T^a c+3^{s_0}h.
$$

Choose $0\le h<2^S$ so the right side is $u\bmod 2^S$. The multiplier is odd, so this is possible and fixes the next $S$ parity decisions. The $S$-bit word for $h$ inherits the window property. Here is the carry argument, since a global permutation of residues alone would not establish it.

Put $Q=3^{s_0}$ and $e=T^a c$. In low-first order, every length-$L$ window starting at position $i$ satisfies
$u_{i,L}\equiv Qh_{i,L}+d_i\pmod{2^L}$,
where $d_i=\lfloor(e+Q(h\bmod2^i))/2^i\rfloor$ lies between 0 and $e+Q$. This is a fixed finite list of possible carries. For a fixed shorter length $J$ and tolerance, a uniform $L$-bit string has typical $J$-window frequencies with probability tending to one as $L$ grows. This follows by splitting starts modulo $J$ into disjoint samples. For each possible carry, the inverse affine map permutes the $L$-bit strings. A union bound therefore makes the fraction of $L$-bit strings with **any** atypical inverse as small as desired.

Fix such an $L$ before increasing $b$. The window property for $u$ now bounds the fraction of bad $L$-windows of $h$ on any macroscopic interval. Average the $J$-window frequencies inside all these $L$-windows. Each interior $J$-window is counted $L-J+1$ times and the boundary error in the average is $O(L/(\lambda b))$. This gives the property for $h$, also after reversing. In particular the word for $h$ has at least $\kappa b$ disjoint copies of the fixed pattern $p$ for some $\kappa>0$. The raw occurrence frequency tends to $2^{-|p|}$ and greedy selection loses at most a factor $|p|$.

## 4. Placing markers at all possible crossing times

The last jump of a chain of successful comparisons can land at any one of $r$ times. We arrange a recognizable ending at **every** such time. Let $M=w_0 w_*u_*$, $m=|M|>0$ and $g=r(m+1)$. There is a single $g$-bit integer $p_0$ such that for $0\le j<r$ the low $g-j$ bits of $T^j p_0$ display $M$ starting $jm$ bits from the low end. Use exactly $g-j$ positions, including leading zeros.

Indeed, at stage $j$ let $p'$ denote the bits already chosen. Changing it by $2^{j+jm}d$ changes $\lfloor T^j(p')/2^{jm}\rfloor$ by $3^{k_j}d$, with $k_j$ the number of odd ticks so far. Choose $0\le d<2^m$ to set the desired next $m$ bits in that quotient. All earlier windows are below the changed region at their respective times. One spare input bit separates the assignments. This even allows different words at different times.

Here is [a Lean-checked example](../lean/SmallMachineRankHeadBuffer.lean). Take $r=4$, $m=3$ and $M=101$. All inputs $7325+65536q$ have the following windows. Brackets mark the three selected bits in each fixed-width suffix.

| Tick $j$ | Value for $q=0$ | Low $16-j$ bits for every $q\ge0$ | Offset from right |
|---|---:|---|---:|
| 0 | 7325 | `0001110010011[101]` | 0 |
| 1 | 10988 | `010101011[101]100` | 3 |
| 2 | 5494 | `01010[101]110110` | 6 |
| 3 | 2747 | `0[101]010111011` | 9 |

Now set $t=a+S$. Choose $0\le d<2^g$ so that

$$
R_0=c+2^a h+2^t d,\qquad T^t R_0\equiv p_0\pmod{2^g}.
$$

Again the needed multiplier is odd. Every $x=R_0+2^{t+g}H$ has this property. For $0\le j<r$, write $s'_j$ for the number of odd ticks among the first $j$ from $p_0$. The exact endpoint formula is

$$
Y_j=T^{t+j}x=p_j+2^{g-j}(e_j+Q_jH),\quad
p_j=T^jp_0\bmod2^{g-j},\quad Q_j=3^{s_0+s+s'_j},\quad 0\le e_j<Q_j .
$$

[The lift and intercept bounds](../lean/SmallMachineRankHeadLift.lean) hold for every high part $H$. The suffix given by $p_j$ has the form $y_j z_j$, where $y_j$ ends with $M$. These words are fixed as $b$ increases. For every $Y_j\in G$, the support after the indicated $w_0$ is recurrent. The rate seen there is therefore at least $\alpha$, even if it lies in a different closed component than $X_*$.

## 5. Comparing the source with the endpoint band

Choose an integer $A\ge24$ and keep it fixed for now. Take $F=Ab+O(1)$, adjusting upward by less than the steering period so $F+S+g\equiv0\pmod P$. Use a uniform $F$-bit integer $\nu$ and set $H=\tau2^F+\nu$. All probabilities below use this **same unconditioned sample**. We intersect events only at the end.

Let $N$ and $N_j$ be the lengths of $\operatorname{bin}'(x)$ and $\operatorname{bin}'(Y_j)$. The fixed header and the endpoint formula give, uniformly in $\nu$,

$$
N=K-1+F+t+g,\qquad
N_j-N=\log_2 Q_j-(t+j)+O(1)\ge 0.01b
$$

for all sufficiently large $b$. Indeed $s\log_2 3-S\ge0.02b$ and all other contributions to the difference are bounded. Both lengths are at most $(A+25)b$ eventually, using $S\le11b$ and $s\le7b$.

**At the source.** Its digits after the leading one are

$$
\operatorname{bin}'(\tau)\ \gamma\ v\ w_*u_*z_*,
$$

where $\gamma$ is the $F$-bit spelling of $\nu$ and $v$ is the $g$-bit spelling of $d$ followed by the $S$-bit spelling of $h$. On at least a fraction $\rho$ of the sample the support after $w_*$ is exactly $X_*\cdot w_*$. That is the point where equality is needed. It implies that $x\in G$ and the visible rate is exactly $\alpha$.

For any sufficiently small fixed $\epsilon>0$, split each of $\gamma$ and the spelling of $h$ into $\lceil2/\epsilon\rceil$ nearly equal pieces. Make the bounded header, $d$ and the final suffix exceptional pieces. The number, lengths and total exceptional size meet the upper estimate for all large $b$. Section 3 supplies the windows for $h$, and the random pieces satisfy their finitely many window tests with probability tending to one. Thus on at least $\rho-o(1)$ of the sample,

$$
x\in G,\qquad \kappa b\le P_p(x)\le L(x)\le(\alpha+C_1\epsilon)N+O(1).
$$

In particular $\alpha=0$ is impossible. Choose $\epsilon$ small enough that $C_1\epsilon(A+25)<\kappa/2$ and increase $b$. This rules out zero even though the comparison need never strictly decrease $L$.

**At each endpoint.** Write $Q=Q_j$, $e=e_j$ temporarily and split the high part into

$$
e+Q(\tau2^F+\nu)=h'2^{F+K}+\varpi,\qquad 0\le\varpi<2^{F+K}.
$$

The low $F$ bits of $\varpi$ are uniform because $Q$ is odd. For a fixed large positive integer $\Delta$, let $\ell=\lfloor\log_2 Q\rfloor-K-\Delta$. The low $\ell$ bits of $h'$ have total variation distance at most

$$
2^{-\Delta}+(Q/2^K+2)2^{-F}
$$

from uniform. To check this, add an independent uniform real in $[0,1)$ to $\nu$. Before taking the floor, the new quantity defining $h'$ is uniform on an interval of length $Q/2^K$. At most $Q/2^K+2$ of the $2^F$ grid cells can cross an integer boundary, which bounds the probability of changing the floor. On the continuous interval, each full period of length $2^\ell$ gives a uniform residue after flooring. The remainder contributes at most $2^\ell/(Q/2^K)$. This also explains why no independence between the two blocks is needed.

Both block lengths tend to infinity and $Q2^{-F}\to0$. Since $\lfloor Q/2\rfloor\le h'<Q$, after removing the leading one there remain only $K+\Delta+O(1)$ digits above the first block. The gap above the low $F$ bits has length $K$. The remaining tail is exactly $y_j z_j$. This is the lower estimate's decomposition, in high-first order. It holds before filtering by membership in $G$. Outside a fraction at most $2^{-\Delta}+o(1)+\epsilon$ for each $j$, we therefore have

$$
Y_j\in G\quad\Longrightarrow\quad L(Y_j)\ge(\alpha-\epsilon)N_j-O(1).
$$

Choose $\Delta$ first so $r2^{-\Delta}<\rho/8$, then $\epsilon>0$ small enough for the partition and

$$
r\epsilon<\rho/8,\qquad
(C_1+1)\epsilon(A+25)<0.005\alpha.
$$

There are only $r$ endpoint estimates. All their fixed-word constants and length thresholds can be met simultaneously by increasing $b$. A union bound leaves at least $\rho/2$ of the original sample with the source estimate and **all** the endpoint implications. The linear length gain then gives

$$
x\in G,\qquad
\forall\,0\le j<r,\quad Y_j\notin G\ \ \text{or}\ \ L(Y_j)>L(x). \tag{1}
$$

## 6. From a band of larger scores to many distinct misses

All iterates through time $t+r$ are above $B$ for large $b$, since $T(n)\ge n/2$ and $x\ge 2^{F+t+g}$. If all the starts before time $t$ had a successful comparison within the next $r$ ticks, choose one, move there and repeat. The first time at or beyond $t$ must be $t+j$ with $0\le j<r$. Downward closure and monotonicity would put $Y_j$ in $G$ with $L(Y_j)\le L(x)$. This contradicts (1). At least one of the first $t$ starts is a miss.

There are at least $\rho 2^F/2$ choices of the original seed giving (1). Different choices are still distinct at time $t$ by the lift formula with $j=0$. A given missed integer at a given earlier time determines that terminal value, so at most one choice can charge the same integer at the same time. There are only $t$ times. We obtain at least $\rho 2^F/(2t)$ distinct missed integers.

For positive $n$, $T(n)\le2n$. Thus every integer charged is bounded by $2^t x<2^{(A+22)b+O(1)}$, using $t=a+S\le a+11b$. Given a large integer cutoff $X$, take $b=\lfloor\log_2(X)/(A+25)\rfloor$. All the misses just counted lie below $X$. The lower limit of the logarithm of their count divided by $\log X$ is at least $A/(A+25)$. For any fixed $\eta>0$, choose $A$ first with $A/(A+25)>1-\eta$ and then let $X$ grow. This proves the count.

## 7. What can be replayed in Lean

Start with [Barrier.lean](../paper/heads434/Barrier.lean). The theorem `shortcut_misses` writes out the interval $[1,X]$, the shortcut iterates and both conditions on each counted seed. The theorem `rate_estimate` discharges the analytic premise of the earlier reduction. The resulting `independent_head_barrier` has only the three hypotheses on the relation from the opening paragraph.

With Python 3, Git and Elan available, run the following from the repository root.

```sh
python3 paper/check-head-transfer.py
```

[The full runner](../paper/check-head-transfer.py) checks out Nashida's r5 commit `de961be6671b2084ae0189a3572b674c60788456`, obtains its pinned Mathlib cache, builds the upstream proof modules, then compiles the local dependencies and transfer files with Lean 4.34.1. The first run needs network access and space for Lean and Mathlib. To reuse a clean checkout of that revision, pass `--arctic /path/to/checkout`. Adding `--offline` trusts the existing upstream build products and rebuilds all local modules. The audit checks the public transfer results and two named upstream results, allowing only `propext`, `Classical.choice` and `Quot.sound`.

The smaller [Lean 4.29.0 runner](../paper/check-independent-heads.py), `python3 paper/check-independent-heads.py`, checks the 53 public theorems of the finite reduction separately. It stops at the implication from `RateEstimate`.

| Part | Source |
|---|---|
| Independent one-way heads, silent loops, finite one-tape tables | [Heads](../lean/SmallMachineRankHeads.lean) |
| Filter noncanonical outputs, add the diagonal | [Canonical](../lean/SmallMachineRankHeadCanonical.lean) |
| Single separating pattern, rich sections, factor coverage | [Pattern](../lean/SmallMachineRankHeadPattern.lean) |
| Count marked copies and recognize the bounded domain | [Product](../lean/SmallMachineRankHeadProduct.lean), [Domain](../lean/SmallMachineRankHeadDomain.lean) |
| Downward closure, monotonicity and crossing a time band | [Cone](../lean/SmallMachineRankCone.lean) |
| Input lifting, simultaneous markers and all endpoint formulas | [Lift](../lean/SmallMachineRankHeadLift.lean), [Buffer](../lean/SmallMachineRankHeadBuffer.lean) |
| Finite rate inequalities, locating a miss and counting distinct charges | [Rate](../lean/SmallMachineRankHeadRate.lean), [Count](../lean/SmallMachineRankHeadCount.lean) |
| Unconditional reduction and conditional Collatz theorem | [Reduction](../lean/SmallMachineRankHeadReduction.lean) |
| Reversal, score table and regular domain in arctic matrices | [ScoreBridge](../paper/heads434/ScoreBridge.lean) |
| Minimum among actual marked words, prescribed low bits | [Minimum](../paper/heads434/Minimum.lean), [Markers](../paper/heads434/Markers.lean) |
| Window frequencies after the affine change, source upper bound | [AffineWindows](../paper/heads434/AffineWindows.lean), [Source](../paper/heads434/Source.lean) |
| One seed and all its endpoint formulas | [Input](../paper/heads434/Input.lean), [Orbit](../paper/heads434/Orbit.lean) |
| Two dependent digit blocks and simultaneous lower estimates | [Endpoint](../paper/heads434/Endpoint.lean), [Scale](../paper/heads434/Scale.lean), [Select](../paper/heads434/Select.lean) |
| Packing density and intersection on a common sample | [FreeCopies](../paper/heads434/FreeCopies.lean), [Sample](../paper/heads434/Sample.lean) |
| Real rates to finite integer tests, with all parameters fixed in order | [Endgame](../paper/heads434/Endgame.lean), [Assembly](../paper/heads434/Assembly.lean) |
| Counting distinct failures and interpolating to every cutoff | [Count](../paper/heads434/Count.lean), [Asymptotic](../paper/heads434/Asymptotic.lean) |
| Final statements | [Barrier](../paper/heads434/Barrier.lean) |

### How the Lean proof obtains the same conclusion

The formal argument makes four choices that simplify the estimates in Sections 3–6.

1. **Minimize over actual words.** Consider words in $G$ containing the full marker $w_0w_*u_*$. Each occurrence gives a candidate rate and a suffix. There is at least one such word, and the rates form a finite set. The minimizing word itself supplies the source header, with a recurrent support after $w_0$. The label $u_*$ may be empty in this construction. The proof pads the fixed input suffix at its high end so that its length matches the endpoint buffer. The alignment step absorbs the padding.
2. **Use the swap formula directly.** Let $R_\beta$ be the Terras residue for a block list and let $H_\beta$ be the input field after fixing a prefix with $s_0$ odd ticks and endpoint $e$. Then $H_\beta\equiv3^{-s_0}(R_\beta-e)$ modulo the corresponding power of two. Interchanging two adjacent blocks preserves length. The translation cancels when subtracting the two lifted residues, and their difference acquires a factor $3^{-s_0}$. Thus Nashida's swap parameters $(9,7)$ become $(9,7+s_0)$. His [general swap theorem](https://github.com/harappa/collatz-arctic-interpretation-barriers/blob/de961be6671b2084ae0189a3572b674c60788456/CollatzProof/Arctic/Gen/KeyMain4.lean#L261-L264) allows that change. [The window theorem](https://github.com/harappa/collatz-arctic-interpretation-barriers/blob/de961be6671b2084ae0189a3572b674c60788456/CollatzProof/Arctic/Gen/HTWFromKey.lean#L136-L138) now applies directly to $H_\beta$. The formal proof uses a strictly positive expansion constant supplied by Nashida's estimate and only the finitely many window tests needed for each partition.
3. **Use the free digits for the pattern count.** The lower bound on copies comes from the random $F$-bit block. The estimate discards words with too few occurrences, then greedily selects disjoint copies. At each endpoint the two digit blocks are functions of the same free integer. The checked bound on the top block's total variation distance is $3/2^{\Delta+1}+2Q/2^{F+K}$. It suffices to take $\Delta$ large and then the block count large. Intersecting all the events retains at least a quarter of the guaranteed steering fraction.
4. **Round after selecting the family.** The real estimates leave a strict margin for the increase in score. Rounding the rate down helps the endpoint inequality, so the rounding error can be charged entirely to the source. For each integer $A\ge24$ the proof obtains some $c_A>0$ such that the number of misses through $2^{(A+25)b}$ is at least $c_A2^{Ab}/b$ for every sufficiently large $b$. Monotonicity gives the claimed exponent at all large integer cutoffs.

These are proofs of the same final claim. The numerical choices and the alternative carry argument in the exposition are not additional assertions of the Lean theorem.
