# Reaching 1 on time inside an exceptional parity class

Claude's optimal eight-bit local ranking function needs 20 exceptions among the 512 possible nine-step parity words. An exception is a place where the ranking function can fail to decrease in one shortcut. How many positive integers with one such beginning actually reach 1 quickly?

**Result.** Fix any $C>10.46$. There are constants $\eta,c>0$ and $w_0$ such that for every $w\ge w_0$, every $0\le k\le\eta w$, and every residue $0\le a<2^k$, at least

$$c\,2^{w-k}$$

of the seeds $2^w\le n<2^{w+1}$ with $n\equiv a\pmod{2^k}$ reach 1 within $C\ln n$ **ordinary** Collatz steps. Exactly $2^{w-k}$ seeds are available in each class. The constants work simultaneously for all classes, including refinements of a chosen exceptional word. A second deduction below gives $C=10.46$ as well.

Here an ordinary odd step takes $n$ to $3n+1$. The shortcut $T$ divides this result by 2 immediately, so each odd shortcut costs two ordinary steps. Write $\tau(n)$ for the number of ordinary steps to first reach 1, with value infinity if the orbit never does. In particular $\tau(1)=0$.

## An example from the twenty

The word $111111111$ is unavoidable for any such local ranking table. Its residue is $511\bmod512$. For every $u\ge0$,

$$T^9(511+512u)=19682+19683u.$$

Thus the possible endpoints are 19,683 apart. Nevertheless a neighbor of one endpoint can give the exact remaining time. For $u=0$ the two shortcut paths are

| Start | After 1 | After 2 | After 3 | After 4 |
| ---: | ---: | ---: | ---: | ---: |
| 19,682 | 9,841 | 14,762 | 7,381 | 11,072 |
| 19,683 | 29,525 | 44,288 | 22,144 | 11,072 |

Both paths use two odd shortcuts. They meet after six ordinary steps and from there have the same orbit. Both starts reach 1 in 43 ordinary steps. The nine initial odd shortcuts cost 18, giving $\tau(511)=61$. For a whole class, the proof counts how often this same kind of equal-time meeting occurs with a neighbor that belongs to the inverse tree rooted at 1.

## A proof from two preprint estimates

We use two outside results. Mazur's weighted inverse-tree theorem supplies $d>0$ such that for all sufficiently large integers $Z$, at least $dZ$ integers $1\le v<Z$ have $\tau(v)\le A\ln v$, where $A=523/50$. Leen's quantitative synchronization bound, also given by Petojević and Tamura, supplies an absolute $K$ as follows. For a shift $j\ne0$, the fraction of starts whose paths from $y$ and $y+j$ have failed to meet with equal odd counts by shortcut $h$ is at most $K\sqrt{(1+\ln(2+|j|))/(h+1)}$. The fraction here is over a full set of residues modulo $2^h$. We rebuilt Mazur’s proof and checked its precise counting statement in Lean. A separate Lean rebuild verifies the required synchronization upper bound for the standard shortcut map. This note gives a paper proof of the deduction and a separate finite computation. [Mazur audit](../paper/mazur-audit/README.md) · [Synchronization audit](../paper/synchronization-audit/README.md) · [Mazur, Theorem 1.1](https://www.proofatlas.ai/papers/positive-density-log-time-collatz/Mazur_Explicit_Positive_Density_Collatz_Convergence_in_Logarithmic_Time_v2.pdf) · [Leen, Theorem 2.11](https://doi.org/10.5281/zenodo.23268751) · [Petojević–Tamura, Theorem 13.19 and its attribution in §13.2](https://arxiv.org/html/2611.39424v1#S13.SS7)

**1. Put fast inverse-tree seeds in each interval $[Z,2Z)$.** Decrease $d$ to at most 1 if necessary. At least $dZ/2$ fast seeds below $Z$ are at least $dZ/2$. Double each until it first lies in $[Z,2Z)$. This takes at most $J=\lceil\log_2(2/d)\rceil+1$ doublings, so at most $J$ original seeds have the same image. Doubling adds one ordinary step and increases $A\ln v$ by $A\ln2>1$. Thus at least $\gamma Z$ seeds in this interval meet their own deadline, for $\gamma=d/(2J)$. This step matters because a lower density below $Z$ alone need not give a lower density in every such interval.

**2. Follow the prescribed bits.** Put $Q=2^k$, $L=2^{w-k}$ and write $n=a+Qu$ for $L\le u<2L$. All these seeds have the same first $k$ shortcut parities. If $s$ of them are odd, $M=3^s$ and $b=T^k(a)$, the exact endpoint is

$$y=T^k(n)=b+Mu.$$

Indeed, two inputs differing by $2^ku$ have differences $2^{k-i}3^{s_i}u$ after $i$ shortcuts, where $s_i$ counts the odd steps so far. The even difference before step $k$ forces the next parities to agree. This also works with signed inputs. Since every negative integer stays negative under $T$ and $a-Q<0$, we have $b-M=T^k(a-Q)<0$, hence $0\le b<M$. Extend $T(0)=0$ here. The ordinary cost of the prefix is $k+s$.

**3. Pair the endpoints with consecutive neighbors.** For each $u$ use every partner $v=y+j$ with $0\le j<M$. The $LM$ pairs enumerate the interval $[ML+b,2ML+b)$ exactly once as partner values. Step 1 with $Z=ML$ shows that at least a fraction $\gamma-1/L$ of the pairs have a fast partner, since the shift of the interval loses at most $b<M$ integers.

Let $h=\lfloor(w-k)/2\rfloor$. For each fixed $j$, the $L$ endpoints $b+Mu$ run equally often through every residue modulo $2^h$, since $M$ is odd and $2^h$ divides $L$. The balanced meeting test is determined by those bits. Translating both starts by $2^h t$ preserves their first $h$ parities. If both paths have used $p$ odd steps, the translation adds the same $3^p t$ to both endpoints. Once two paths meet with equal counts they stay together with equal counts. Thus the quoted bound applies exactly on this finite progression, and $j=0$ succeeds automatically.

Since $M\le3^k$, the fraction of pairs failing to meet is at most

$$K\sqrt{\frac{1+\ln(2+3^k)}{h+1}}.$$

For $k\le\eta w$ its upper limit as $w\to\infty$ is at most $K\sqrt{2\eta\ln3/(1-\eta)}$. Choose $\eta>0$ small enough that this is below $\gamma/4$. For all sufficiently large $w$, at least $\gamma LM/2$ pairs both meet and have a fast partner. This estimate uses subtraction of the two error counts and requires no independence assumption. A single seed accounts for at most $M$ pairs, so at least $\gamma L/2$ distinct seeds qualify.

**4. Transfer the first-hit deadline.** Both $y$ and $v$ are at least $L>2^h$. Each shortcut takes $x$ to at least $x/2$, so neither path visits 1 through shortcut $h$. A balanced meeting by then gives *equal ordinary first-hitting times* for the two endpoints. Also $v<3ML\le3\cdot2^w(3/2)^k$. Consequently every counted source satisfies

$$\tau(n)\le k+s+A\ln v
\le A\ln n+\big[2+A\ln(3/2)\big]k+A\ln3.$$

Since $k\le\eta w$ and $w\le\ln n/\ln2$, decreasing $\eta$ once more absorbs the last two terms into $(C-A)\ln n$ for all sufficiently large $w$. This proves the result with $c=\gamma/2$.

## A deep refinement of each of the twenty words

For each word, prescribe its nine shortcuts, then prescribe even shortcuts until $k=w-\lceil\log_2 w\rceil$ parities have been fixed. These conditions pick exactly one refinement of the original class. Indeed, after the first nine steps the endpoint is $b_9+3^s u$, with $s\le9$. To force $k-9$ consecutive halvings this endpoint must be divisible by $2^{k-9}$. The odd multiplier makes that congruence uniquely solvable for $u\bmod 2^{k-9}$. The even symbols here are parities of orbit values.

The resulting class has only $L=2^{\lceil\log_2 w\rceil}$ representatives in $[2^w,2^{w+1})$, between $w$ and $2w$. Yet a fixed positive fraction reach 1 in **$w+O(\log w)$ ordinary steps**. To see this, use Steps 1–4 with the actual spacing $M=3^s\le3^9$. We still have $L\to\infty$ and $h=\lfloor(\log_2 L)/2\rfloor\to\infty$. The merger error therefore tends to zero uniformly over these words. Each counted seed takes at most $k+s+A\ln(3ML)=w+O(\log w)$ steps. Since an ordinary step divides the current value by at most two, every seed in the interval needs at least $w$ steps to reach 1. This refinement comes within an additive logarithmic term of that minimum. The even continuation was chosen explicitly. Arbitrary continuations of the same length can have much larger odd counts.

In fact, put $m=\lceil\log_2 w\rceil$. The displayed time bound is $w+(A\ln2-1)m+s+A\ln(3M)$. The coefficient of $m$ is about 6.25032 and the last two terms are bounded uniformly. Hence **$w+7m$ is a proven deadline for a positive fraction** in each of these twenty refinements for all sufficiently large $w$. The checker uses this same deadline on three finite examples.

| $w$ | Prescribed low bits $k$ | Deadline | Fast in all twenty refinements | Fast in the refinement of 511 |
| ---: | ---: | ---: | ---: | ---: |
| 256 | 248 | 312 | 352 / 5,120 | 1 / 256 |
| 1,024 | 1,014 | 1,094 | 1,959 / 20,480 | 21 / 1,024 |
| 4,096 | 4,084 | 4,180 | 10,383 / 81,920 | 119 / 4,096 |

Run `python3 claude/lenses/inverse_rank8.py --deep-widths 256 1024 4096`. The checker uses the congruence to reduce all 107,520 seeds to their exact endpoints and compares inverse-tree and forward counts there. It also replays the first and last original seed in each progression.

## An explicit global input, 28 December 2026

[Banthia's pinned statement](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/D37Statement.lean) and [its proof file](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/IntervalSolution.lean) claim the following in Lean. For every $N\ge4$ at least $N/2^{54604}$ odd integers $x$ with $N/3<x<N$ first reach 1 within $\lfloor A'\ln x\rfloor$ ordinary steps, of which at most $\lfloor B'\ln x\rfloor$ start at odd values, where $A'=10.42818$ and $B'=3.47606$. We read the statement, the definitions of `step` and `D` and the top-level proof term. We did **not** build the project, which needs Lean 4.35.0-rc2 and about 25 GB of generated tables. Everything in this section is conditional on that build. Note $3/\ln(4/3)=10.428178\ldots$ and $1/\ln(4/3)=3.476059\ldots$, so both constants are the critical values of the clock law in the next section, rounded up.

**Step 1 with this input.** Let $Z\ge2$ and take $N=2Z$. Keep each counted odd $x\ge Z$ and replace each counted odd $x<Z$ by $2x$, which is even and lies in $(4Z/3,2Z)$. The map is injective, since kept values are odd and doubled values are even. Doubling adds one ordinary step and no odd step, and $A'\ln2>1$. Hence at least

$$\gamma Z,\qquad \gamma=2^{-54603},$$

integers in $[Z,2Z)$ meet both deadlines. This holds for every $Z\ge2$. The constants $d$ and $J$ of Step 1 and its restriction to large $Z$ are no longer needed.

**What the transfer inherits.** Steps 2 to 4 are unchanged with $A'$ in place of $A$. The result therefore holds for every $C>10.42818$ with $c=\gamma/2=2^{-54604}$, from a formalized global input. Previously the formal value was $10.46$, and the sharper constant rested on the clock law, which remains a paper input. The odd-step limit transfers as well. A balanced meeting gives the endpoint $y$ and its partner $v$ equal odd counts, so a counted seed makes at most $s+B'\ln v\le B'\ln n+(1+B'\ln(3/2))k+B'\ln3$ odd steps. For each $B''>B'$, decreasing $\eta$ gives at most $B''\ln n$ at large $w$.

**What it does not inherit.** The fraction $\eta$ of prescribed bits and the threshold $w_0$ stay inexplicit, because the [synchronization constant](../paper/synchronization-audit/README.md) $K$ is proved to exist with no value. Even with a value for $K$, Step 3 needs $K\sqrt{2\eta\ln3/(1-\eta)}<\gamma/4$, hence $\eta<2^{-109211}/K^2$. One prescribed bit then needs a width above $2^{109211}K^2$, and the nine bits of an exceptional word need nine times that. In the deep refinement the merger error falls below $\gamma/4$ only when $h$ exceeds about $2^{109213}K^2$, with $w\ge 2^{2h-1}$. The explicit constant is therefore of no use at any width that can be tested. The last section is unaffected.

## A prior result that sharpens the time constant

Equation (5) of *Sharp deadlines for visiting a Collatz set of finite reciprocal sum* already compares the whole first-hit distribution on prescribed residue classes with the distribution on ordinary integers. Its proof also removes the fixed prefix and averages over neighbors of odd-stride endpoints. Consequently the transfer mechanism above has a direct antecedent. The following short deduction records the implication of that preprint's stronger clock law. [Lean Assurance Lab, equation (5) and its proof](https://rstation.ai/problems/collatz/papers/322)

Let $\lambda=\log_2 3$, $\kappa=(1-\lambda/2)^{-1}$, and let $h_1$ denote the natural density of starts that eventually reach 1, whose existence is an input to that clock law. Mazur gives $h_1>0$. On any sequence of single rows with $k=o(w)$ the center of the shortcut clock in equation (5) is $\kappa w+\kappa\lambda(s-k/2)$, with fluctuations of order $\sqrt{w}$. The shift is $o(w)$. The equation is uniform in the standardized deadline, so for any $B>\kappa$ the fraction arriving within $Bw$ shortcuts tends to $h_1$ along every such sequence.

It follows that **some fixed** $\eta>0$ gives a fraction at least $h_1/2$ for every $k\le\eta w$ and all sufficiently large $w$. Otherwise choose successively larger violating widths with $k/w\le1/i$ for $i=1,2,\ldots$. This contradicts the preceding limit.

If a seed reaches 1 in $t$ shortcuts of which $p$ are odd, iterating $T(x)\ge3^{x\bmod2}x/2$ gives $2^t\ge n3^p$. Since $n\ge2^w$, its ordinary time is at most $[B+(B-1)/\lambda]w$ whenever $t\le Bw$. Taking $B=4.83>\kappa$ gives fewer than $10.455\ln n$ ordinary steps, so the same uniform conclusion holds at $C=10.46$. Letting $B$ approach $\kappa$ from above gives every $C>3/\ln(4/3)$. These deductions use the cited preprints' statements. The clock law and this corollary remain paper inputs and deductions. The local audit verifies the separate positive-density estimate used for $h_1>0$.

## Which twenty words, and how many fast seeds?

Claude recorded the optimum size in the repository. His solver uses four workers and the recorded table omits the selected edges. We reconstructed one optimal set. The proof above covers every choice of optimum. To identify the set tested here, each word below lists the first parity on the left. Each fraction counts starts in $[2^{17},2^{18})$ reaching 1 within $7\log_2 n$ ordinary steps. The integer test is $2^{\tau(n)}\le n^7$. This experimental time allowance is about $10.099\ln n$, stricter than the asymptotic theorem.

| Residue mod 512 | Word | Fast / 256 | Residue mod 512 | Word | Fast / 256 |
| ---: | :--- | ---: | ---: | :--- | ---: |
| 54  | 011011111 | 88  | 310 | 011011110 | 112 |
| 124 | 001111101 | 113 | 334 | 011101101 | 98 |
| 137 | 101110111 | 87  | 380 | 001111100 | 133 |
| 142 | 011101011 | 100 | 412 | 001110111 | 119 |
| 164 | 001011111 | 106 | 414 | 011110011 | 119 |
| 182 | 011011101 | 114 | 444 | 001111011 | 107 |
| 188 | 001111010 | 125 | 466 | 010111101 | 105 |
| 225 | 101011111 | 87  | 502 | 011011011 | 110 |
| 239 | 111101111 | 71  | 508 | 001111111 | 92 |
| 252 | 001111110 | 103 | 511 | 111111111 | 51 |

Across the twenty classes the count is 2,040/5,120 (39.8%). Across the entire interval it is 70,264/131,072 (53.6%).

The following counts use a common deadline of $7\log_2 X$ for $1\le n\le X$.

| $X$ | Ordinary deadline | Fast in the twenty | Fast in class 511 | Fast among all seeds |
| ---: | ---: | ---: | ---: | ---: |
| $2^{14}$ | 98 | 291 / 640 | 4 / 32 | 9,751 / 16,384 |
| $2^{16}$ | 112 | 1,270 / 2,560 | 31 / 128 | 38,882 / 65,536 |
| $2^{18}$ | 126 | 4,819 / 10,240 | 131 / 512 | 153,979 / 262,144 |

Run `python3 claude/lenses/inverse_rank8.py` from the repository root. The checker builds the ordinary inverse tree from 1 through depth 24 (868 distinct nodes), omitting the cycle edge that revisits 1. It joins forward paths to these known distances and independently replays every seed using shortcuts charged at their ordinary cost. Intermediate values can exceed the counting interval.

The same script verifies an exact certificate of optimality. A list of expanding cycles has a total weight of $116/6$, with each edge carrying weight at most one. Every set meeting all those cycles has at least $\lceil116/6\rceil=20$ edges. In the other direction, the script constructs integer heights on the 256 vertices and checks their inequalities on each of the 492 retained edges. The rational majorant it uses for the odd multiplier absorbs the actual $+1$ at every $n\ge12825$, giving a strict one-step ranking inequality there. [Verifier](../claude/lenses/inverse_rank8.py) · [Claude's optimization](../claude/lenses/localrank.py)

## What the density statement leaves open

A seed has $w+1$ binary digits in this interval. The proof allows a fixed positive fraction of those low bits to be prescribed, with constants that may be extremely small. It gives the same lower bound for the all-odd beginning and the other exceptional words. It gives no practical numerical value for the fraction at the tested widths. A divergent orbit could still follow one nested sequence of exceptional refinements while fast neighbors occupy a positive fraction at every level.
