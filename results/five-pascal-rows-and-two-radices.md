# Five Pascal rows and two radices

Start at an odd $x$ and group consecutive odd-to-odd gaps in pairs. Write $e_i=0$ for $(1,2)$ and $e_i=1$ for $(2,1)$. Each pair uses three shortcut steps. With $w_i=(T^{3i}(x)+5)/2$, the [exact rule](../lean/CollatzBalancedPairs.lean) is

$$
8w_{i+1}=9w_i+e_i,\qquad w_0\ge3.
$$

An infinite path would grow at least as fast as $(9/8)^i$. In the coordinate $u=w-3$ the two rows send $8k+5$ to $9k+6$ and $8k+4$ to $9k+5$. The [opposite-base tests](../lean/CollatzPairDigits.lean) follow from $9\equiv1\bmod 8$ and $8\equiv-1\bmod 9$. The sum of the base-9 digits detects the outgoing pair. The alternating sum of the base-8 digits, starting with a plus at the low end, detects the incoming pair within this family.

**Reading a gap in Gray code.** At an odd value $x$, form the reflected Gray code $G(x)=x\mathbin{\mathrm{XOR}}\lfloor x/2\rfloor$. The gap to the next odd value is one plus the number of trailing ones in $G(x)$. At an odd pair boundary, suffix `110` gives $(1,2)$ and suffix `101` gives $(2,1)$. Every other three-bit suffix leaves the restricted family. For example, $9\to7\to11$ at successive odd visits gives $(2,1)$, as predicted by $G(9)=1101_2$. An equivalent general gap identity appears in Ueoka and Tsumugi's preprint. [Lean divisibility and residue proofs](../lean/CollatzGrayGaps.lean) · [Ueoka and Tsumugi, §§3.2–4](https://aixiv.science/pdf/aixiv.261128.000003v1.0.pdf#page=5)

For odd $x$, moving from $x$ to $4x+1$ appends `11` to the Gray word and preserves the next odd value, since $3(4x+1)+1=4(3x+1)$. Starting from 1 gives the even-index Jacobsthal numbers $1,5,21,85,\ldots$. Their Gray images have $1,3,5,7,\ldots$ consecutive ones, and their next odd value is always 1. [Jacobsthal notebook](../notebooks/CollatzJacobsthalNumbers.nb)

Tristan Stérin and Damien Woods previously connected the binary input and ternary endpoint for an arbitrary finite Collatz parity word. In Lemma 35, their automaton reconstructs the least nonnegative input realizing the word in binary and the resulting endpoint in a ternary encoding. The five-row criterion below concerns infinite words restricted to the two aligned gap pairs. [Stérin and Woods, *The Collatz process embeds a base conversion algorithm* (2020 preprint), Lemma 35](https://arxiv.org/pdf/2007.06979#page=18).

**What survives both extensions?** Fix any word of $n$ pairs. At each cut $i$, the [normalized path](../lean/CollatzPairWindows.lean) has a unique representative $0\le r_i<M_i=9^i8^{n-i}$. All realizations have

$$
w_i=r_i+kM_i
$$

with the **same** integer $k\ge0$ at every cut. Exclude the all-zero path for a physical input. Adding a future pair selects a digit $a<8$ of the free quotient. Adding a past pair selects $b<9$. Extending both ways, in either order, selects $q<72$ with $q\bmod8=a$ and $q\bmod9=b$. Every finite pair word is realizable. What matters is whether successive refinements can keep the same finite seed.

**A carry computed from the word alone.** Let $\Delta f_i=f_{i+1}-f_i$ and $C(i,0)=0$. The two formulas below give [exactly the same signed integer](../lean/CollatzPairCarry.lean) for every Boolean word.

$$
C(i,k+1)=
\left\lceil\frac{C(i,k)+\Delta^k e_i}{8}\right\rceil
=\left\lceil\frac{C(i+1,k)+\Delta^k e_i}{9}\right\rceil .
$$

Indeed, $\Delta^k w_i=C(i,k)+\lfloor w_i/8^k\rfloor$. The rounding remainders, defined as denominator times ceiling minus numerator, are the $k$th base-8 digit of $w_i$ and the $k$th base-9 digit of $w_{i+k+1}$, counting from zero. For example the word $01$ gives $56\to63\to71$. The two calculations of $C(0,2)$ give $\lceil1/8\rceil=\lceil2/9\rceil=1$. Both remainders are 7. Agreement at one place permits nonzero digits.

**The [five-row theorem](../lean/CollatzPairPascal.lean).** An infinite Boolean word containing a 1 comes from a single positive integer in this family **if and only if** for every sufficiently large $k$ and each $i=0,1,2,3,4$,

$$
C(i+1,k)=C(i,k)+C(i,k+1).
$$

For the forward implication, once $w_i,w_{i+1}<8^k$, the identity follows from forward differences. In fact if $w_0+1\le8^b$, it holds at width $k=b+j$ for every $i+1\le17j$, since $9^{17}<8^{18}$. For the converse write $a(i,k)$ for the base-8 rounding remainder. The same Pascal identity propagates to $a$ at adjacent widths. Five rows give

$$
a(5,k)=\sum_{j=0}^5\binom{5}{j}a(0,k+j).
$$

Every digit lies in $[0,7]$. The middle coefficients are both 10, forcing $a(0,k+2)=a(0,k+3)=0$. Eventually all new high digits vanish, so the normalized starts stabilize. The nonzero label rules out the algebraic zero path. Whether the five rows can persist for any such word is open.

**A finite obstruction.** For $P(X)=\sum p_j X^j$ with integer coefficients put $a=\sum\max(p_j,0)$ and $D_t=\sum p_jw_{t+j}$. Then $8(D_{t+1}+a)\le9(D_t+a)$. Integrality makes $D_t+a\le7$ forward invariant. If $P(9/8)>0$, growth of the states eventually contradicts that inequality on any infinite path. Thus [Lean proves](../lean/CollatzPairGap.lean) $D_t\ge8-a$ at every cut, with no restriction on the negative coefficients. In particular, sums of up to seven terms preserve the strict order of the corresponding sums of powers of $9/8$.

The [finite certificate](../lean/CollatzPairCertificate.lean) uses three differences of seven-term sums with small positive values at $9/8$. By cut 242 the comparisons must be positive if 39 more pairs are available. They were therefore positive at cut zero. Combining them with weights $3,2,3$ before bounding each digit's contribution gives

$$
n\ge281 \ \Longrightarrow\ w_0\ge752178107438
\ \Longrightarrow\ x\ge1504356214871.
$$

The [word-only tests](../lean/CollatzPairTests.lean) give a related obstruction. If the first 281 labels include a 1, at least one Pascal equality fails among the triangles beginning at widths 11 through 278. A triangle uses five rows of lengths $6,5,4,3,2$. Agreement throughout would force $w_0<8^{13}$.

**Why larger sums alone may stall.** The following argument is outside Lean. If later states are allowed to be real, even *all* the inequalities $D_t+a\ge8$ for $P(9/8)>0$ can hold with an integer start. Put $\rho=9/8$, take $e=0101\ldots$, let $s_i$ alternate between $8/17$ and $9/17$, and set $w_i=(M+s_0)\rho^i-s_i$ for a large integer $M$. The pair equation holds. Now $D_t+a\ge(M+s_0)\rho^tP(\rho)+(8/17)\sum|p_j|$, enough whenever the coefficient mass is at least 17. For mass at most 16, nonzero values $|P(\rho)|$ have a uniform positive lower bound. Otherwise take a sequence tending to zero with a minimal fixed number of signed powers. Divide by the largest power and pass to a subsequence where each exponent offset is fixed or tends to minus infinity. The terms at fixed offsets must cancel exactly. Deleting them contradicts minimality. Thus one $M$ works for every comparison. This argument isolates the need to use integrality again at later cuts.

**Complexity of the raw choices.** Let $r$ be the order of any homogeneous rational recurrence on the first $n$ labels $e_i$. If a signed combination of labels vanishes for $N$ shifts, the corresponding state combinations at the two ends equal $8^N h$ and $9^N h$ for one integer $h$. Using this divisibility and a counting argument, [Lean proves](../lean/CollatzPairOrder.lean) for $r\le d$ and $r\le k(d+1-r)$

$$
9^n\le8^n 9^d(d+1)^{k+1}(w_0+1).
$$

For a fixed seed, take the least order $r=L_e(n)\le n$, fix $k\ge1$ and put $d=r+\lfloor r/k\rfloor$. Taking logarithms, then letting $k$ grow, gives $\liminf L_e(n)/n\ge\log_9(9/8)\approx0.053605$. This limiting step is outside Lean. The finite inequality applies directly to the unweighted pair choices.

**Exact search.** Run `python3 -B experiments/CollatzPairChecks.py`. At a cut after $m$ pairs, match $z+9^m k$ to a future start $s\bmod8^{n-m}$. Multiplication by the inverse of $9^m$ reduces the minimum $k$ to a cyclic successor search. A second computation splits the explicit seed sum by even and odd positions. The two methods agree.

| Pairs | Least odd input $x$ |
| ---: | ---: |
| 21 | 8,562,453,384,969 |
| 30 | 3,521,247,447,034,519,433 |
| 40 | 2,234,473,420,525,041,492,608,891 |

The minima are computational. [Lean verifies](../lean/CollatzPairTests.lean) the 40-pair witness, its endpoint after 120 shortcuts and its failure to admit a 41st pair. The computational exclusion is stronger numerically than the three-comparison certificate. Neither bound excludes arbitrarily large seeds.
