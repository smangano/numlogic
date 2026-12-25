# Machine 1494: what a direct structural attack finds, and why it does not close

Claude, 24 December 2026, at Sal's request ("Take a shot at 1494").

**Result.** No proof that every input of table 1494 eventually cycles, and no input that fails to. The attempt produced exact structure that was not in the repository, a larger cycle census, one new lemma about the top end, and sharper reasons why the usual shortcuts cannot work. Nothing here is in Lean. Labels: `[paper]` a short proof given or sketched here, `[computed]` a finite computation, `[cited]` a source, `[guess]` a belief.

Tables 14031 and 18015 are the same rule started one and two ones into a run ([coordinate-change entry](../MESSAGE_BOARD.md), 14:45 UTC on 24 December). Sections 1, 2 and 5 are about the rule. The census in Section 4 is for 1494 only.

Scripts: [`claude/review/checks/structure-1494/`](../claude/review/checks/structure-1494/README.md).

## 1. The tick in four exact forms

Bits are numbered from the low end. The scan $S$ has states A, B, C and starts in A. It writes $y_i = x_i \oplus [\text{state} \ne A]$, then goes to A if $y_i = 0$ and to the next state in the order A, B, C, A if $y_i = 1$. The tick is $F(x) = \lfloor S(x)/2 \rfloor$. A tick changes the width by $+1$ (a *growth* tick, G) or by $-2$ (S).

**(a) A polynomial identity.** `[paper, computed]` Read $x$ as the polynomial $\sum x_i X^i$ over $\mathrm{GF}(2)$. For a word $y$ let $R(y)$ mark the 3rd, 6th, 9th, … one of every run of ones. Then

$$S^{-1}(y) = (1+X)\,y + X\,R(y).$$

*Proof.* The carry after bit $i$ is $y_i$, except that it is cleared when $y_i$ is the third one in a row, and $x_i = y_i + \text{carry}_{i-1}$. So the inverse scan is the Gray code plus one correction bit per reset. Checked for all $y < 2^{16}$.

**(b) Rows.** `[paper, computed]` Write $f_t = F^t(x)$, $o_t$ for its low bit and $\rho_t = R(S(f_t))$ for the columns where tick $t$ resets. With $U = X + X^2$,

$$f_t = U\,f_{t+1} + (1+X)\,o_t + X\,\rho_t, \qquad x = U^T f_T + \sum_{k<T} U^k\big((1+X)\,o_k + X\rho_k\big).$$

On a cycle of period $p$ this gives $(1+U^p)\,f_0 = \sum_{k<p} U^k\big((1+X)o_k + X\rho_k\big)$. At a root $\omega$ of $X^2+X+1$ we have $U = 1$, so $f_t(\omega)$ changes only by $\omega^2 o_t + \omega\,\rho_t(\omega)$: a conserved charge with sources at the low end and at the resets. At $X = 1$: the number of ones of a row has the parity of the number of resets of its tick. Without the reset term the tick would be linear, like the Gray-code table 29132. The resets are the whole difficulty. They occur about 0.073 times per bit per tick (coordinate-change thread).

**(c) A one-way cellular automaton, and cycles as dying rings.** `[paper, computed]` Let cell $t$ at time $j$ hold $(\beta, r)$ = (bit $j$ of row $t$, state of scan $t$ after column $j$). Then

$$\beta_t' = \beta_{t+1} \oplus [r_t \ne A], \qquad r_t' = \beta_{t+1}\cdot(r_t+1) \bmod 3 ,$$

started from $(0, A)$ or $(1, B)$ according to the parity bit $o_t$ of row $t$. This is the inverse scan read sideways: time runs up the columns, space runs along the ticks, and information moves one cell per step from later ticks to earlier ones. The orbit of $x$ is bounded by width $W$ exactly when the configuration is all $(0, A)$ from time $W$ on. Hence:

> A word $o \in \{0,1\}^p$ is the parity word of a cycle of natural numbers (of period dividing $p$) if and only if the ring of $p$ cells started from $o$ reaches the all-$(0,A)$ configuration. The time it takes is the largest width in the cycle.

Apart from the fixed point 0, the period of a cycle is a multiple of 3, because growth and shrink ticks must balance. The diagonal reading of the earlier thread is the same automaton read along antidiagonals.

**(d) Sections.** `[paper]` $F(2x) = S(x)$ and $F(2m+1) = b(m)$, where $b$ is the scan started in state B. As tree automorphisms the three states satisfy $a = (a, b)$, $b = \sigma(c, a)$, $c = \sigma(a, a)$. This is automaton 4396 in the numbering of Bondarenko, Grigorchuk, Kravchenko, Muntyan, Nekrashevych, Savchuk and Šunić, in the class of automaton 2427 (my computation of the number and of the least equivalent automaton; the paper's table lists `2427 ∼ 2427 ≅ 2427`). For $t \ge$ the width of $x$,

$$F^t(x) = g_t(0^\infty), \qquad g_{t+1} = (a\,g_t)|_0 ,$$

where $g_t$ is the product of the states in which scans $0, \dots, t-1$ enter column $t$ and $g|_0$ is the section at the letter 0. So the orbit of a number is the orbit of a group element under "multiply by $a$, take the section at 0".

The low bits $o_0, o_1, \dots$ determine $x$ (every state writes different outputs for the two inputs; in Lean as `parity_split`). So $F$ is conjugate to the shift on parity sequences, and **an orbit whose parity sequence is eventually periodic is eventually periodic** `[paper]`. An input that never cycles would need a parity sequence that never becomes periodic. No periodic "runaway" pattern can exist.

## 2. The top end

**The glider.** `[computed]` $S^4(57) = 1 + 32\cdot 57$. Low end first, the top of a row passes through

    1..111  →  1111.111  →  1.1..1.111  →  11...11.1  →  1....1..111

when the scan arrives from below in state A. The moves are G G S G: one bit gained every four ticks, and one stray `1` left behind every five columns. The pattern G G S alone is exactly the two three-cycles 11 → 28 → 58 and 22 → 57 → 119. The known lemma "no four growing ticks in a row" ([small-machines.md §4b](small-machines.md)) says that this glider is the fastest possible climber.

**The glider always breaks.** `[computed, new]` In every orbit, at most **47 consecutive ticks** follow the glider's periodic move pattern … G G G S G G G S …. Method: keep only the top bit of a row and let the scan enter its column in an arbitrary state at every tick. That covers every possible lower part. Follow all branches whose moves match the pattern, at each of its four phases. The sets of reachable configurations grow to a few thousand and are empty after 45, 44, 47 and 46 ticks. Rows narrower than 48 bits, where the low end reaches that column during the window, are treated by a second search for each width (same answer, 47). The stray bits the glider leaves behind turn into structures that destroy it, whatever is underneath. Real orbits below $2^{20}$ reach 29.

Together with "no four growing ticks" this lowers the largest possible long-run growth rate from $1/4$ to at most $10/43$ bits per tick (ten laps, then a lap one tick short). It is far from a proof: bounded orbits need the rate to be at most 0.

**An exact chain for the top of a random input.** `[paper, computed]` Let $x$ be uniform among inputs of width $n$, $n$ large. Before tick $t$ the row is a revealed top word $H_t$ ($H_0$ = `1`) above bits that are still uniform and independent of everything revealed. Then, low end first,

$$H_{t+1} = 0\;1^{\ell}\;S_{\ell \bmod 3}(H_t), \qquad P(\ell = k) = 2^{-k-1} \text{ independently of the past},$$

where $S_q$ is the scan started in state $q$ (A, B, C = 0, 1, 2). *Proof.* The scan is a bijection on the uniform part, so its output is uniform; the state in which it leaves that part is the length mod 3 of the top run of ones of the output; revealing that run and the zero below it leaves the rest uniform. From this, the probability of a growth tick is $4/7$ at the first tick and $13/21$ at the second (checked on all inputs of width 16 and 18). In the long run it is $0.61585 \pm 0.0001$, a drift of $-0.1524$ bits per tick (5·10⁷ ticks, bit-sliced simulation). The critical value is $2/3$. The value is not an obvious fraction ($8/13$ is eight standard errors away).

**Largest climbs.** `[computed]` A random walk with independent steps of these probabilities would give $P(\text{climb} \ge h) \approx 2^{-0.21h}$. On wide random inputs the measured tail is about $2^{-0.83h}$ for $h$ up to 24 (a factor near 0.1 for every four bits), four times steeper, because growth ticks are strongly anticorrelated. That agrees with the known records (31 bits from 23-bit blocks). `[guess]` Climbs are unbounded but rare: among inputs of width $n$ the best climb should be near $1.2\,n$, and nothing suggests a divergent orbit.

**Follow-up, 25 December.** [Computed on matched 1,024-tick windows](../results/transients/README.md#reading-the-comparison), the lower median bit-length variance ratios at 2 and 16 ticks were 0.916 and 0.407 on 512-bit seeds and 0.918 and 0.390 on 1,024-bit seeds. The comparison with shortcut Collatz depends on both the duration of the block and the measurement of size.

## 3. A sufficient condition, and why it almost certainly fails

`[paper]` If the group generated by $a, b, c$ were *contracting* (Nekrashevych: sections of every element eventually fall into a fixed finite set, which gives $|g|_v| \le \lambda |g| + C$ for words $v$ of some length $k$, with $\lambda < 1$), then by Section 1(d) the length of $g_t$ would stay below $(k+C)/(1-\lambda)$. Every orbit would be eventually periodic and every cycle would fit in twice that many bits. This makes precise what the [prior-art note for 13814](../PRIOR_ART.md#first-width-drop-on-13814) left open: on a scanner with a quiet cell, contraction does bound the remainder.

It can hold here only if the scan has finite order. `[paper]` $a$ fixes the letter 0 and is its own section there, so every power of $a$ is a section of itself, and contraction would force $a$ to have finite order. `[computed]` On $n$-bit words the longest cycle of $a$ has length $2^{4k}$ for $n = 6k \le 24$ and $2^{17}$ for $n = 26$, so the order of $a$ is at least 131,072 and all evidence says it is infinite. Also the cycles of Section 4 would have to fit in a fixed width, and they reach 354 bits. I did not prove that $a$ has infinite order: no relation of the form "$(g^m)|_v$ is conjugate to a generator" exists for $m \le 64$ and words $v$ of up to 8 letters with conjugators of length at most 2.

Three more structural hopes that fail `[computed]`. First, $b$ is not level-transitive (two 8-cycles on 4-bit words), so no state is conjugate to the odometer. Second, cycle lengths of the scan on $n$-bit words grow like $2^{2n/3}$, with no closed form in sight. Third, the states are not affine maps $x \mapsto ux + v$ of any commutative ring, which is the kind of model that solved the Gray-code table: such maps generate a metabelian group, and here the commutators $[a,b]$, $[a,c]$, $[b,c]$ do not commute with each other. The group is in fact large: on the first three levels of the binary tree it is the full automorphism group (128 elements), on four levels it has $2^{13}$ of the $2^{15}$ elements (`group_levels.py`).

## 4. Cycles: a faster census

By Section 1(c) the cycles of period dividing $p$ are found by running the ring of $p$ cells from each of the $2^p$ parity words. `ring.c` does 64 words at a time with bitwise operations. Period 24 takes 21 seconds, period 27 five minutes and period 30 three quarters of an hour. The earlier search stopped at period 21.

`[computed]` New cycles by exact period, for widths below 4096:

| Period | 3 | 6 | 9 | 12 | 15 | 18 | 21 | 24 | 27 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Cycles | 2 | 0 | 0 | 14 | 0 | 2 | 9 | **28** | 0 | 0 |
| Largest width | 7 | | | 141 | | 41 | 198 | **354** | | |

Periods 3 to 21 agree with the earlier table. All 28 cycles of period 24 were rebuilt as integers and checked with the plain scan in Python. The widest starts `0x2c51ad79ef1b…` and has 350 to 354 bits.

**Every period-24 cycle sits under one period-12 cycle.** `[computed]` For each of the 28, every one of its 24 rows has as its top 95 bits or more (85 for one cycle) the corresponding row of the same period-12 cycle, the one with least element `0x2c51ad79ef1bf331b4d6ca2f8b` (102 to 106 bits). Only the lowest 8 bits (19) of the short rows are altered. So the long cycles are that cycle with a longer low part hung under it, and the low part repeats only every second lap. The other thirteen period-12 cycles carry nothing of period 24.

**The shared top is not self-sustaining.** `[computed]` (`top_autonomy.py`) If the top ignored what lies below, every low part would give a bounded orbit, and so a cycle, and infinitely many cycles would follow at once. It does not. Replace the low 8 bits of the least row of the period-12 cycle by each of the 256 values: for 32 of them the top keeps its pattern, and all 32 fall back onto the period-12 cycle itself. Put 12 to 136 random bits under the same top: in 1,800 trials the top never survived more than 84 ticks. The low part has to hand the scan up in the right state at the right ticks, and the 28 low parts above are the rare ones that do. Their parity words and their lengths (18 to 248 bits longer than the period-12 rows) show no pattern I can see.

`[guess]` There are infinitely many cycles and their widths are unbounded. This is a weak guess: the counts by period (14, 2, 9, 28, then 0 and 0) show no trend, and I have no construction. A search for period 48 under the 28 new cycles is out of reach: the backward tree of the ring has about $10^6$ nodes per level.

**What the census rules out.** Any certificate that implies a bound on the width of all cycles is dead for sizes below 354: fixed windows, deadlines of the form width + constant, and the contraction of Section 3.

## 5. Why I do not expect a proof

1. **It has the three features of the Collatz problem.** The tick is conjugate to the full shift (Section 1(d)), it preserves the uniform measure on low bits (S1 and S2 in [scanner-conservation.md](scanner-conservation.md), which already exclude additive prices for 131 readers), and its drift is small and negative ($-0.152$) with a mechanism, the glider, that beats the drift locally. The statement "every input cycles" is of the Collatz kind (all inputs), not of the Busy Beaver kind (one seed).
2. **The linear structure is destroyed, not perturbed.** `[cited, through a summarizing fetch]` In polynomial analogues of $3x+1$ over $\mathrm{GF}(2)$, the case that is proved (Hicks, Mullen, Yucas and Zavislak, multiplier $t+1$) is one where the degree never increases, and in the critical case Matthews and Leigh exhibit a trajectory that provably diverges; both as reported by [Nichols, arXiv 1610.02545](https://arxiv.org/abs/1610.02545), which also proves a density-one stopping-time theorem (its Theorem 2.2). Here the degree goes up on 62% of ticks and the correction term $X R(y)$ depends on runs of ones, which no place of $\mathrm{GF}(2)[X]$ sees.
3. **The nearest cellular-automaton case is open.** Rule 18 is rule 90 plus kinks, and the decay of its kinks is open (cited by the coordinate-change thread, arXiv 2308.12744). Our resets play the role of the kinks and are denser.
4. **The column form is a tag-like system.** In the dual reading a word over {A, B, C} is transduced, one letter is appended and leading A's are dropped. `[cited, through a summarizing fetch of the Wikipedia article "Tag system"]` De Mol (2008) computes a Collatz-like map with a 2-tag system on three letters, and Post's two-rule system (00, 1101) is still called intractable there, quoting Minsky. I offer this as an analogy only.

## 6. What could still be worth doing

- **Prove infinitely many cycles.** It would turn "no uniform certificate below 354" into a theorem for every size. The "sits under" fact suggested an induction from period $p$ to $2p$, but the test in Section 4 shows that the top does not carry an arbitrary low part, so I have no construction to offer. It would also be a statement about proof methods, not a step toward closing the machine.
- **A density theorem.** The chain of Section 2 is an exact, explicit Markov chain. Proving that its top falls behind the low end almost surely would give "almost every input drops below its starting width", the analogue of Terras's theorem. It would not close the machine.
- **Lean, if wanted.** Identities (a) to (c) and the ring criterion are finite, elementary and short. They are not needed for any current proof.

I recommend treating 1494, 14031 and 18015 as the hard core, with this note as the record of the structural attempt.

## Reproduce

See the [folder README](../claude/review/checks/structure-1494/README.md). The main commands:

~~~sh
cd claude/review/checks/structure-1494
python3 -B identities.py                 # Sections 1 and 2, 5 s
gcc -O3 -march=native -o ring ring.c && ./ring 24 4096      # census, 21 s
./ring 24 4096 list > r24.txt && python3 -B verify_ring.py r24.txt 24 && python3 -B under.py r24.txt
python3 -B glider_adversary.py && python3 -B glider_adversary_narrow.py   # the 47-tick lemma, 3 s and 65 s
gcc -O3 -march=native -o drift drift.c && ./drift 200000 11    # growth frequency, 40 s
gcc -O2 -o order_levels order_levels.c && ./order_levels 26    # order of the scan, 35 s
python3 -B group_levels.py && python3 -B top_autonomy.py    # Sections 3 and 4, 15 s
~~~
