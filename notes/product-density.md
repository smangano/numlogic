# Parity of the number of ones at two Collatz endpoints

Consider one pair $x,y=T^d(x)$ on a shortcut Collatz orbit. Can a collection of finite-state comparisons certify that $y$ ranks below $x$? A **miss** means that the pair is distinct and none of the comparisons certifies a decrease. It says nothing by itself about whether the seed reaches 1.

**Result.** Among pairs missed by the width and numerical comparisons, a positive fraction have matching parity of the number of ones and agree on all the other two-state tests. The fraction is bounded below uniformly on sufficiently wide inputs. Write $p=\log_3 2$, $H_2(p)=-p\log_2 p-(1-p)\log_2(1-p)$ and $c=1-H_2(p)=0.05004447\ldots$. This is the classical rate in [Lagarias, Theorem D, equations (2.17)–(2.18)](https://web.williams.edu/Mathematics/sjmiller/public_html/355Sp24/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf#page=7), for the density of seeds that have never descended by a given time. Here we compare a **single endpoint** with its start. For uniform $n$-bit positive seeds, the fraction missed after adding every two-state language product is

$$
\Theta\left(\frac{2^{-cd}}{\sqrt d}\right)
\qquad (d\to\infty,\ n\ge 2d+92).
$$

This is a **hand proof** for the selected comparisons with $L=2,6,12$. The [last section](#adding-the-fixed-end-window-comparisons) includes a version with all fixed end-window comparisons. The unrestricted two-head question remains open. The experiment also tests narrower inputs outside the proof.

## The comparisons

A binary word is canonical, with no leading zeros. Read it from the least significant bit. Use $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$, without stopping at 1.

* **Width baseline.** Allow numerical decrease, both numerical directions within a fixed width, and both orders on width residues. For $L=2$ compare widths mod 2, for $L=6$ mod 2 and 3, and for $L=12$ mod 3 and 4. Together with numerical decrease, the [width family](../paper/heads434/DepthFamily.lean) misses exactly the distinct pairs with a positive width gain divisible by $L$.
* **Full-word products.** For each language $S$ accepted by a complete binary deterministic finite automaton with at most two states, add the comparison $x\in S,\ y\notin S$. It cannot certify two decreases in succession, so it is transitive and well founded. Complements are included. Surviving all products means the two words give the same final state in each of the 16 transition tables starting at state zero. Relabeling covers the other start state.

Four states per reader suffice for the $L=2$ experiment. Two copies of a two-state automaton can run on separate tapes with the joint state recording both results. This includes the width parity test. For numerical decrease, track the order at the last unequal bit while reading both words, then allow a fourth accepting state for a nonempty surplus on the first tape alone. Equal-width orders just use the three paired states. The [residue readers](../paper/heads434/DepthWidth.lean) used for the larger moduli cost up to 9 or 12 states. Even at $L=2$ this collection is only a subset of all four-state comparisons.

[Demaine et al.](https://arxiv.org/abs/1103.4513) study how many states suffice to separate two words. Here the words must be endpoints of the same orbit. [Yolcu, Aaronson and Heule](https://arxiv.org/abs/2105.14697) study Collatz termination using string rewriting and establish a barrier for natural matrix interpretations of a unary encoding. Their certificates and our binary pair comparisons have different acceptance conditions. See the [comparison of methods](../PRIOR_ART.md#finite-state-rankings).

### A small miss

Starting at 539 gives $539,809,1214,607,911,1367,2051$. The first and last words, printed in the usual direction, are `1000011011` and `100000000011`. Their widths are 10 and 12. They contain five and three ones, respectively. Each has a zero and starts with a single one. No two-state product catches this pair, and the gain of two escapes the $L=2$ baseline.

These four features suffice for **every** positive word.

1. Width parity.
2. Parity of the number of ones.
3. Presence of a zero.
4. Parity of the length of the leading run of ones.

Each letter acts on two states by identity, swap, or reset to a constant. If both letters permute the states, the first two features suffice. If 1 resets, the final bit read is 1. If only 0 resets, the last zero read and the remaining run of ones determine the result, with the all-ones word handled separately. Conversely each feature has a two-state test. For the last one, reset on 0 and swap on 1. The checker compares this description with the literal tables on all 8,191 positive words through 13 bits.

## What the sampling showed

The [script](../paper/check-product-density.py) made 5,675,607 draws across 73 settings of $(n,d)$, reusing each draw for all three moduli. These are estimates for **uniform seeds**, weighted as explained below. The final column gives the estimated fraction of baseline misses that also evade the products, with one paired standard error.

| 256-bit seeds, $L=2$ | Width baseline | With products | Retained |
|---:|---:|---:|---:|
| 40 ticks | 0.012890 | 0.004047 | 31.40% ± 0.39% |
| 60 | 0.008383 | 0.002108 | 25.15% ± 0.30% |
| 80 | 0.003036 | 0.001068 | 35.18% ± 0.29% |
| 100 | 0.001286 | 0.000256 | 19.92% ± 0.30% |
| 160 | 0.0001662 | 0.00004931 | 29.67% ± 0.30% |
| 240 | 0.000006973 | 0.000002042 | 29.28% ± 0.27% |

The simple mean of the retention ratios was **28.25%** at even depths 40–100 and **28.03%** at depths 110–240 in steps of ten. Among pairs already matching the leading-run and zero tests, the corresponding mean rates of matching population-count parity were 50.01% and 50.14%. The leading bits depend on the multiplier and help explain the oscillations. The proof below requires no independence assumption.

In a separate run at $n=2d+256$, $d=40,60,\ldots,480$, we fitted a straight line to $-\log_2(P\sqrt d)$ against $d$ for each estimated probability $P$.

| $L$ | Width slope | With products |
|---:|---:|---:|
| 2 | 0.049294 | 0.049414 |
| 6 | 0.048673 | 0.049009 |
| 12 | 0.044104 | 0.044296 |

The fitted slopes change little within each row. Even numerical decrease alone gives 0.049350 on this grid. The $L=12$ fits near 0.044 are visibly below 0.050044. The asymptotic conclusion comes from the bounds proved below. A slope fitted on this finite grid cannot establish it. At 480 ticks and $L=2$ the estimated full miss probability is $(4.158\pm0.046)\times10^{-10}$, far below what a few hundred thousand uniform draws can resolve.

At [Claude's settings](../claude/review/checks/product_relation_density.py), $n=d+64$, $L=6$, and depths 40, 60, 80, 100, 120, our independent retention estimates are 0.411, 0.180, 0.258, 0.273, 0.284. Claude obtained 0.39, 0.17, 0.25, 0.26, 0.32. His additional three-state experiment had zero survivors among 28,627 unweighted baseline hits. Its sampling mixture differs from the population distribution. Those counts do not decide the three-state exponent.

### Reconstructing a seed from its odd ticks

By the [Terras–Everett parity correspondence](https://dna.hamilton.ie/tsterin/coreli/docs/), each word of $d$ parities fixes one residue modulo $2^d$. For $n>d$, the number $s$ of odd inputs has exact weight $w_s=\binom ds/2^d$. Within a stratum choose $s$ positions uniformly without replacement. Start $B=0$ and for each chosen position $j$ in increasing order, starting the clock at zero, replace $B$ by $3B+2^j$. With $A=3^s$ we obtain

$$
2^d y=Ax+B,\qquad
a=-A^{-1}B\bmod 2^d,\qquad x=2^dt+a.
$$

Choose $t$ uniformly among $(n-d)$-bit integers. The inverse exists since $A$ is odd. The largest possible $B$ comes from the last $s$ positions and equals $2^{d-s}(3^s-2^s)$. Integer bounds on $y$ let the program skip strata incapable of a positive eligible gain. It also checks the exact numerical threshold on every grid point.

Every eligible stratum gets at least 64 draws. For each modulus, divide the stratum weight by the largest eligible weight for that modulus. Take the largest applicable ratio $r$ and use $\max(64,\lceil16000r^{0.65}\rceil)$ draws. This allocation depends only on $(n,d,s)$. Estimate $P$ by $\sum_s w_s\hat P_s$ with estimated variance $\sum_s w_s^2\hat P_s(1-\hat P_s)/(N_s-1)$. The ratio error uses the same draws for both events, applying the delta method to the full indicator minus the estimated ratio times the baseline indicator.

[Data](../paper/product-density.csv) include the exact numerical baseline, weighted estimates, standard errors and conditional fractions. Run from the repository root with Python 3.10 or newer and the standard library. The recorded run used Python 3.15.2.

```sh
python3 -B paper/check-product-density.py
python3 -B paper/check-product-density.py --simulate --workers 6 --output /tmp/product-replica.csv
```

The first command verifies the finite checks and reports the saved data. The second regenerates the grid. The checks compare direct iteration and literal tables with the reconstruction on every seed for $(n,d)=(10,6),(12,8),(16,12)$. At $(16,12)$ they agree on 1,695 baseline misses and 497 product misses for $L=2$, and 52 and 10 for $L=6$.

## Why the exponent survives

### A pairing lemma for the number of ones

Let $f(z)=(-1)^{\operatorname{popcount}(z)}$, the balanced Thue–Morse sign. Fix **any** odd $A\ge3$ and integer $C\ge0$. Put $r=C\bmod 2$, $h=(A-1)/2+r$. Let $N$ be a power of two with $N\ge8h$. In any interval of $2N$ consecutive nonnegative integers $t$ starting at an even number, at least $1/16$ of the values give each possible sign of

$$
f(t)f(At+C).
$$

Pair $t=2u$ with $2u+1$. Their signs are opposite. Setting $z=Au+\lfloor C/2\rfloor$, their images are $2z+r$ and $2(z+h)+(1-r)$. Thus their **image signs agree** precisely when $f(z+h)\ne f(z)$. Each such pair supplies one of each product sign.

Since $A$ is odd, the $N$ consecutive values of $u$ run through all residues of $z$ modulo $N$. Write $h=2^vH$ with $H$ odd, $M=N/2^v$, and $z\bmod N=2^v w+\ell$ with $0\le\ell<2^v$. Fix $\ell$. In each aligned group of four $w$'s in $[0,M/2)$ choose the even $w$ with $w+H\equiv1\bmod4$. The next $w+1$ belongs to the same group. Then

* $f(w)$ and $f(w+1)$ are opposite because $w$ is even.
* $f(w+H)$ and $f(w+H+1)$ are equal because their last two bits are 01 and 10.

Adding $H\le M/8$ never carries out of this block of $M$ residues. For either candidate the high bits above the residue modulo $N$ and the low $\ell$ cancel in the sign comparison. This holds even though the high bits can differ between candidates. Exactly one candidate gives a sign change. There are at least $N/8$ successful pairs, proving the claim.

### What follows from the classical correlation formula

The same finite bound follows from classical Thue–Morse autocorrelation, going back to Mahler. [Baake and Coons, equations (3.1)–(3.2)](https://arxiv.org/pdf/2209.07102#page=4) give the limiting mean $\eta(h)$ of $f(z)f(z+h)$ by the recursions

$$
\eta(1)=-1/3,\qquad \eta(2m)=\eta(m),\qquad
\eta(2m+1)=-\frac{\eta(m)+\eta(m+1)}{2}.
$$

Induction gives $|\eta(h)|\le1/3$ for all $h\ge1$. Hence the limiting fraction of sign changes at shift $h$ is $(1-\eta(h))/2\ge1/3$.

Fix $h$ and a power of two $N\ge8h$. For $0\le j<N-h$, adding $h$ to $qN+j$ leaves the high part $q$ unchanged, so the two factors $f(q)$ cancel. Let $D$ count mismatches among these $N-h$ residues. Every aligned block of length $N$ has at most $D+h$ mismatches, including those that carry into the next block. Taking the limit over whole blocks therefore gives

$$
D\ge N/3-h\ge5N/24.
$$

The progression in the pairing lemma visits every residue once. These $D$ guaranteed mismatches alone supply at least $5/48$ of the $2N$ inputs for **each** product sign. This deduction holds for every eligible $h,N$ without a uniform rate of convergence. We keep the elementary $1/16$ bound above so the main argument is self-contained. The condition $A\ge3$ excludes $A=1,C=0$, where the relative sign is always positive.

[Morgenbesser, Shallit and Stoll](https://arxiv.org/abs/1009.5357) also study digit parity at multiples. Here the application must simultaneously control the leading bits, widths, and the affine offset determined by each parity word. Three-state tests can additionally count ones modulo three. One pair of inputs cannot supply all three possible relative residues, so this proof gives no three-state bound.

### Put both endpoints in the same leading-run class

Suppose $d\ge144$ and $n\ge2d+92$. Let $s_0=\lceil pd\rceil$. We can choose $s=s_0+j$ and $e=12m$ with

$$
1 < \frac{3^s}{2^{d+e}} < \frac{19}{16},
\quad 0<e\le84,\quad 0\le j\le53.
$$

Indeed $3^{s_0}/2^d\in[1,3]$. The open intervals with left endpoints $2^{12m}/3^j$ and right endpoints $19/16$ times the left endpoints cover $[1,3]$ when we take the following pairs in order.

$$
(m,j)=(7,53),(2,15),(4,30),(6,45),(1,7),(3,22),(5,37).
$$

The script checks successive overlaps by exact fractions. Also $3^{144-53}>2^{144}$, and the ratio $3^{d-53}/2^d$ grows with $d$, so $s\le d$.

Fix any length-$d$ parity word with this $s$. Its seeds are $x=2^d t+a$, and $y=At+C$ with $A=3^s$, $C=(Aa+B)/2^d$. Restrict $x$ to the high prefix 100, of relative size $1/4$. Then $1/2\le x/2^n<5/8$. Because $0\le B\le3^d-2^d$,

$$
\frac12 \le \frac{y}{2^{n+e}}
< \frac{95}{128}+\frac{(3/2)^d}{2^{n+e}} < \frac34.
$$

Thus $y$ has width $n+e$ and prefix 10. Both words have a zero and a leading run of exactly one. Since $12\mid e$, each baseline misses the pair.

The remaining $t$ range starts at $2^{n-d-1}$ and has length $2^{n-d-3}=2N$. Here $N=2^{n-d-4}\ge8h$ since $h\le(A+1)/2\le2^{d+e}$ and $e\le84$. As $f(x)=f(a)f(t)$, the pairing lemma gives $f(x)=f(y)$ at least $1/16$ of the time, whatever the sign of $a$. This proves the explicit lower bound

$$
P_{\rm full}(n,d;L) \ \ge\ \frac{1}{64}\,\frac{\binom ds}{2^d}.
$$

For the upper bound a miss has $y>x$. With $n\ge2d+92$ we have $B<3^d<x$. Thus $3^s<2^d$ would imply $y<x$. Consequently the missed fraction is bounded by the binomial upper tail starting at $s_0$. The ratio of consecutive terms from there is at most $(1-p)/p<1$. Stirling's formula gives order $2^{-cd}/\sqrt d$ both for the first term and for the lower bound with its bounded displacement $j$. This proves the stated order. It does not require a limiting value for the ratio of the two miss probabilities.

## Adding the fixed end-window comparisons

Fix a per-reader state bound $Q\ge1$, high window $k\ge1$ and low window $b\ge0$. On unequal widths these readers may use both widths and the corresponding windows. On equal widths they may see everything. Each relation must be transitive and well founded. Add **all** these readers to the numerical, width and two-state product tests. The same order holds for all sufficiently large $d$ and $n\ge 2d+C_{Q,k,b}$ for a fixed constant. Here is the adjustment.

1. Take $L_*=\mathrm{lcm}(12,1,\ldots,Q)$. Choose $e=mL_*>0$ and $s=pd+O_{Q,k}(1)$ with $1<3^s/2^{d+e}<1+2^{-k-4}$. To see uniformity, let $\alpha=\log_2 3$. The positive multiples of $L_*/\alpha$ are dense modulo one since $\alpha$ is irrational. A finite initial segment has all circular gaps smaller than $\log_3(1+2^{-k-4})$. Translating by $d/\alpha$ preserves the gaps. Take a point strictly within that distance below an integer $s$. This bounds $m$ independently of $d$.
2. Force prefix $1^k00$ on $x$. The normalized input belongs to $[1-2^{-k},1-2^{-k}+2^{-k-2})$. The multiplier raises it by less than $2^{-k-4}$ and the normalized additive error is eventually below $2^{-k-4}$. Hence $y$ has width $n+e$ and also exactly $k$ leading ones.
3. Among the first $d$ parity bits require the first $b$ to be odd and $s$ odd in total. Require the **next** $b$ bits after tick $d-1$ to be odd as well. A run of $b$ odd inputs is equivalent to $b$ trailing ones, by iterating $T(x)+1=3(x+1)/2$ on odd inputs. Thus both words share the observed ends with the all-ones word of their own width. The Lean lemma [`reject_ends`](../paper/heads434/LevelTwo.lean#L53) rules out every such reader for $n\ge Q$.
4. Each allowed parity word now fixes $a=x\bmod 2^{d+b}$. Write $x=2^{d+b}t+a$. Then $y=2^b(3^s t+C')+(2^b-1)$ for a fixed nonnegative integer $C'$, since the last $b$ bits of $y$ are fixed. The extra bits multiply the two signs by fixed factors. The prefix leaves $2^{n-d-b-k-2}$ consecutive $t$ starting at an even integer. Half that length exceeds $8h$ once the width constant is large enough, since $3^s=O_{Q,k}(2^d)$. Apply the same pairing lemma.

The high prefix costs $2^{-k-1}$ among $n$-bit seeds. The low parity constraints have weight $\binom{d-b}{s-b}/2^{d+b}$ independently of that prefix. At least

$$
\frac{2^{-k-1}}{16}\,\frac{\binom{d-b}{s-b}}{2^{d+b}}
$$

of all seeds therefore evade every comparison simultaneously. The ratio $\binom{d-b}{s-b}/\binom ds$ tends to $p^b$, and the numerical upper bound still applies. This uses the existing Lean rejection lemma. The counting and pairing arguments are written proofs. Readers that jointly process both interiors in arbitrary ways remain outside the result.
