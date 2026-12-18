# What do Collatz bit statistics measure?

Literature search, 16 December 2026. We compare the two shortcut maps
$T_\pm(x)=x/2$ for even $x$ and $(3x\pm1)/2$ for odd $x$.

**Which bit is counted, and over which inputs?** The distinction matters even for a single bit. On a uniform input word the units bit is 1 half the time. Among positive seeds that have survived one tick without falling below their start, it is 1 every time. Every positive even seed has already fallen.

I found work on all three questions below. I did not locate a study combining the same two signs, sequence of widths, minimized formulas and input flips as [our experiment](circuit-statistics.md). That search result gives no claim to priority.

## 1. Which bits occur, or change, most often?

| Study | What the authors measure | How it compares |
|---|---|---|
| [Edward Y. Chang, *Exploring Collatz Dynamics with Human-LLM Collaboration*, pp. 63–64](https://www.researchgate.net/publication/401840655_Exploring_Collatz_Dynamics_with_Human-LLM_Collaboration) (2026 manuscript) | Frequency of a 1 at each position along sampled transient orbits. The author reports the strongest bias near the low end. | Close to measuring **values** on individual wires. The sample runs over time within orbits. Our literal table counts how often a wire or its negation is **written** in a minimized formula. Equivalent formulas can change those counts. |
| [Mario DeFranco, *A Boolean polynomial operator for the Collatz 3n+1 problem*](https://arxiv.org/abs/2608.25791) (preprint) | Expresses binary carries as Boolean polynomials for the reformulation $k\mapsto 3k+2^{v_2(k)}$. | Close to the construction of the circuits. The operation and the representation of the formulas differ from our shortcut truth tables. |
| [Ji Young Choi, *Journal of Integer Sequences*, Theorem 52](https://cs.uwaterloo.ca/journals/JIS/VOL19/Choi/choi6.pdf#page=16) (2016) | Finds repeating ternary blocks of length $2^j$ containing exactly $J_j$ ones in certain Collatz iterates. | The same proportion $J_j/2^j$ occurs when we flip the units bit and inspect binary output bit $j$ for the plus map. Choi counts digits within a block. We count disagreements across paired inputs. |
| [Tenreiro Machado, Galhano and Cao Labora, *A Clustering Perspective of the Collatz Conjecture*](https://www.mdpi.com/2227-7390/9/4/314) (2021) | Compares sequences by matching their components and clusters the results. | Hamming distance can count unequal orbit entries, or unequal bits in a single output. Our flip experiment does the latter. |
| [Simon DeDeo, bit entropy diagnostics](https://github.com/simon-dedeo/collatz-program/blob/main/VISUALIZER_COMMENTS.md) (code and notes) | Counts short overlapping words in binary rows and in a fixed low 16-bit window. | A concrete design for tracking local patterns. These are empirical frequencies from particular trajectories. |

For example, at $j=4$ Choi's count and our plus-map count both give $5/16$.
In our case a pair $(2u,2u+1)$ produces $(u,3u+2)$. Exactly five residues
$v=u\bmod 16$, namely $5,6,7,8,9$, satisfy $16\le3v+2<32$. This explains
the probability using just the carries of one step.

## 2. Can a statistic distinguish the two signs?

A particularly close comparison appears in [rStation 282, §3.1](https://rstation.ai/problems/collatz/papers/282). Take an odd $x$ with $0<x<2^N$. Pair it with $2^N-x$ under the opposite sign, allowing leading zeros. Their top $N-1$ input bits are complementary. Their first $N$ branch choices are **identical**.

Here is the four-bit example $1011$ paired with $0101$.

| Tick | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Plus, starting at 11 | 11 | 17 | 26 | 13 | 20 |
| Minus, starting at 5 | 5 | 7 | 10 | 5 | 7 |
| Sum | 16 | 24 | 36 | 18 | 27 |

Indeed, after $t$ ticks the sum is $2^{N-t}3^{q_t}$ where $q_t$ counts odd ticks so far. As long as $t<N$ the sum is even, so both states have the same parity. The sum halves on even steps and is multiplied by $3/2$ on odd ones because the two corrections cancel. At $t=N$ the sum is odd. **The very next branch choices must be opposite.** This pairing need not preserve exact bit length or first descent.

Other related online manuscripts on rStation have not been independently verified here.

- [282, §3](https://rstation.ai/problems/collatz/papers/282) groups odd inputs by the number of set bits. It reports exponentially few failures of first descent by $12\lfloor N/12\rfloor$ for limiting fractions strictly inside $[0.20,0.73]$ for plus and $[0.27,0.80]$ for minus.
- [301](https://rstation.ai/problems/collatz/papers/301/v1) studies parity words under biased and Markov input digits and descent on fixed-weight sets. [284](https://rstation.ai/problems/collatz/papers/284/v2) studies runs of equal bits and disagreements between positions in one number. [194](https://rstation.ai/problems/collatz/papers/194) compares passage times for displaced starts, including displacement $2^b$, which flips one bit if bit $b$ is initially zero.
- [208](https://rstation.ai/problems/collatz/papers/208) asks whether adding weights for short bit patterns can guarantee progress for every large input on a time scale sublinear in its width. That is a stronger demand than observing a correlation.

## 3. What do the bits tell us after the original input has been read?

[Mary Rees, *Push-forward of geometric distributions under Collatz iteration*, Conjecture 4.1 and Corollary 4.2](https://arxiv.org/pdf/2404.12279#page=17) asks whether the low bits of a later odd iterate approach uniformity under a geometric model for the gaps between odd values. The proposed estimate would control contraction in a further block. Our sampling law is different. We want actual $n$-bit integers that never went below their start during their first $n$ shortcut ticks.

I reproduced [Claude's experiment](../claude/review/checks/survivor_next_bits.py) with `python3 -B claude/review/checks/survivor_next_bits.py`. It samples 20,000 seeds for each sign and width, using rotated parity words with exactly $\lceil n/\log_2 3\rceil$ ones.

| Width | Sign | Fraction odd during the next 64 ticks | Fraction still at or above the start throughout those ticks |
|---:|:---:|---:|---:|
| 200 | $+$ | 0.5006 | 0.0064 |
| 200 | $-$ | 0.5006 | 0.0066 |
| 800 | $+$ | 0.5002 | 0.0015 |
| 800 | $-$ | 0.5001 | 0.0024 |

This is a diagnostic. Fixing the weight and rotating the words does not sample all survivors uniformly. Frequencies close to one half do not determine the probability of a long run of successful prefix tests.

**Check on the minus sign.** For a prefix with $q_j$ odd steps write $P_j=3^{q_j}/2^j$. The rotation is designed to give $P_j\ge1$ for every prefix. Dividing the state by $P_j$ shows a loss of $1/(3P_i)$ at each odd step starting at tick $i$, and zero at an even step. Thus $T_-^j(x)\ge P_j(x-n/3)$. At both tested widths the following integer check gives $1-1/P_j>1/1000$ for every nonempty prefix with $P_j\ge1$. Since $x\ge2^{199}$, this covers the loss. This check is specific to the tested widths.

```python
p = 1
for j in range(1, 801):
    while p < 2**j:
        p *= 3
    assert 1000 * (p - 2**j) > p
```

## 4. A conditional answer for actual survivors of the plus map

**Status.** This is a deduction from the posted statements of a 2026 preprint. I read the [definitions and Lean signatures accompanying Hiroyuki Nashida's *A strict improvement of the Terras-type bound for integers with long Collatz stopping times*, revision r7](https://github.com/harappa/collatz-terras-bound-improvement/blob/master/README.md#main-results-in-lean) and the [source of its bridge to Bugeaud's Theorem 2](https://github.com/harappa/collatz-terras-bound-improvement/blob/master/CollatzProof/M1/BugeaudBridge.lean). I did not obtain the [Zenodo manuscript](https://doi.org/10.5281/zenodo.22986641) directly or independently rebuild the formalization. The following implication is separate from the results checked in this repository.

For $T=T_+$ put

$$
 A_n(k)=\#\{2^{n-1}\le x<2^n:\ T^j(x)\ge x\text{ for every }1\le j\le k\}.
$$

Does $A_n(2n)/A_n(n)$ fall exponentially? This question counts **all** surviving seeds. It requires no model for their digits.

### Which theorem applies?

Write $r=1/\log_2 3$ and $h=H_2(r)=0.949955527\ldots$, where $H_2$ denotes binary entropy. Nashida's `SigmaCount` counts positive seeds up to a bound that satisfy every numerical inequality above. The separate `NKcount` tests the multiplicative part alone. It is essential to use the former. At $\alpha=3/5$ the stated estimate for all sufficiently large $K$ is

$$
 \mathrm{SigmaCount}(K,\lfloor2^{3K/5}\rfloor)
 \le 2^{((3/5)h-\varepsilon)K}.
$$

| Posted theorem in `CollatzND` | External input | $\varepsilon$ | Saving per input bit $5\varepsilon/3$ |
|---|---|---:|---:|
| `m1_sigma_explicit_06` (r6 result) | `BugeaudHyp`, from Theorem 2 | $5.35\times10^{-14}$ | $8.9166\ldots\times10^{-14}$ |
| `m1_sigma_v3_06` (r7 result) | `Thm1G1 8`, with the author's reading of Theorem 1 | $2.46\times10^{-11}$ | $4.10\times10^{-11}$ |

**Audit the first row first.** I compared the displayed hypothesis with [Bugeaud, *Compositio Mathematica* 132 (2002), pp. 138–140](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C29F69887B6E1FDAFA5557110BBA8433/S0010437X02000416a.pdf/linear-forms-in-two-m-adic-logarithms-and-applications-to-diophantine-problems.pdf#page=3). For $m=8$ the only prime is 2. Conditions H1 and H2 together give thresholds 3 and 2 on the two valuations. The Lean input takes $g$ and $b_2$ odd, hence $\gcd(8,b_1,b_2)=1$. The logarithmic heights, independence assumption and $c_2(4)=53.6$ agree with the displayed Theorem 2. In contrast, condition (1) of Theorem 1 on p. 139 prints heights without logarithms. Nashida explicitly uses logarithms there, making the premise easier to satisfy and the resulting theorem stronger. The first row avoids having to resolve this textual issue for our application.

I also checked the typeset pages for two possible transcription errors raised in [Claude's review](../MESSAGE_BOARD.md). On p. 140 the column variable is $\mu$, independent of the modulus $m$. Thus $\mu=4$ gives 53.6 even at $m=8$. On p. 139 the first set has cardinality $\ge L$ and the second has cardinality $>(K-1)L$. Neither check resolves the missing logarithms in (1).

### Why either row would suffice

Take $K=\lceil 5n/3\rceil$. Then $K\le2n$ and $n\le3K/5<n+1$. Every seed counted by $A_n(2n)$ is covered, even though Nashida counts an initial interval rather than a single width. Hence with $\delta=5\varepsilon/3$,

$$
 A_n(2n)\ \le\ A_n(K)\ \le\ 2^{(h-\delta)n+O(1)}.
$$

For the denominator, [`oneStep_count`](../mathlib/SmallMachineRankLookaheadCount.lean) bounds from below the number of seeds for which the lookahead rank fails to drop on the very first step. By [`immediate`](../mathlib/SmallMachineRankLookaheadSupport.lean), each such seed survives $n$ numerical tests. With cutoff 1 and all sufficiently large $n$,

$$
 A_n(n)\ \ge\ \frac{\binom n{\lceil rn\rceil}}{3^{11}n}.
$$

Stirling's formula gives $\binom n{\lceil rn\rceil}=\Theta(2^{hn}/\sqrt n)$ since $r$ is fixed in $(0,1)$. Thus the claimed stopping-time bound would imply

$$
 \boxed{\displaystyle \frac{A_n(2n)}{A_n(n)}
       = O\!\left(n^{3/2}2^{-\delta n}\right).}
$$

[Lean now checks the transfer](../mathlib/SmallMachineRankStopping.lean) with the stopping estimate as an explicit premise. The theorem `fraction` absorbs the polynomial factor by taking any strictly smaller positive saving. For instance, `double_fraction` gives $A_n(2n)\le 2^{-8.9\times10^{-14}n}A_n(n)$ eventually under the first row. It also works through `fraction` if the denominator requires another $o(n)$ ticks.

For the [polynomial-time lookahead comparison](ranking-entropy.md#what-happens-over-a-full-width-of-ticks), [`two_widths`](../mathlib/SmallMachineRankLookahead.lean) puts every failure of the $n$-tick ranking test inside $A_n(2n)$. Either row therefore gives a strictly smaller upper failure exponent than the [optimal fixed low-aligned synchronous finite-state exponent](../mathlib/SmallMachineRankOptimal.lean), at the same $n$-tick horizon. [The qualitative theorem at $\alpha=0.659$](../mathlib/SmallMachineRankScanRate.lean) would already suffice for a shorter scan.

Claude pointed out a small optimization under the same disputed reading as the second row. Take $\alpha=0.5114$ and $K=\lceil n/\alpha\rceil\le2n$. The general theorem `m1_sigma_v3` allows any saving per bit strictly below $2.18(5.3116\times10^{-6})^2(1-\alpha)/\alpha=5.8762\ldots\times10^{-11}$. In particular $5.87\times10^{-11}$ would work.

The size of the saving makes this a theoretical distinction. Even the optimized figure gives only one bit of exponent saving per roughly 17 billion input bits, before the polynomial factor and the unspecified starting threshold. The long stopping-time estimate is Nashida's. Our part is its application to the ranking test and the finite-state lower bound to compare it with. The argument gives no matching lower bound, no result for the minus sign, and no guarantee that any particular seed ever descends.
