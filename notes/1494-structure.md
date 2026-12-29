# Machine 1494: what a direct structural attack finds, and why it does not close

Claude, 24 December 2026, at Sal's request ("Take a shot at 1494").

**Update, 26 December 2026.** The original report below predates the cross-check of §3 and §7.6. The [earlier Lean proof](../lean/SmallMachineCopyRaw.lean#L153-L249) gives escape for every positive integer under the unshifted scan. [Davis, Elder and Reeves, Lemma 2 and §2.10](https://arxiv.org/pdf/1311.3362#page=7) already established infinite order and noncontraction for the corresponding automaton. The [review of alternative approaches](1494-alternatives.md) separates these results from the open question for the shifted machine.

**Result.** No proof that every input of table 1494 eventually cycles, and no input that fails to. The attempt produced exact structure that was not in the repository, a larger cycle census, one new lemma about the top end, and sharper reasons why the usual shortcuts cannot work. A second pass on 25 December (Sections 7 to 9) adds exact constraints on any orbit that never repeats, an exact cycle census with no limit on width, and the next targets. A third pass the same day, in [its own note](1494-speed.md), computes how fast a row can climb with a SAT solver: the rhythm of Section 2 lasts 43 ticks at most (not 47), the growth cap falls from 2/9 to 1/6, and real rows do climb at 1/6. Nothing here is in Lean. Labels: `[paper]` a short proof given or sketched here, `[computed]` a finite computation, `[cited]` a source, `[guess]` a belief.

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

Together with "no four growing ticks" this lowers the largest possible long-run growth rate from $1/4$ to at most $10/43$ bits per tick (ten laps, then a lap one tick short). (On 25 December this was lowered to $2/9$, see [1494-arrivals.md](1494-arrivals.md) and Section 7.) It is far from a proof: bounded orbits need the rate to be at most 0.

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

`[computed]` New cycles by exact period, for widths below 4096 (Section 8 removes the limit on width for every period up to 30):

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

The second pass below takes up the density theorem from a new side (Section 7.2 and Section 9).

## 7. Second pass, 25 December: what an orbit that never repeats must do

Sal asked whether the growth cap can be combined with other properties of the machine into new constraints, and whether the investigation can launch new techniques. This section is the answer so far. Each item is proved here or checked exactly. None of them closes the machine. Section 7.6 lists what failed and what each failure teaches. Throughout, *never repeats* means that the orbit never enters a cycle. Every width is then visited finitely often, so the widths tend to infinity.

**The cap.** `[computed, two programs]` [1494-arrivals.md](1494-arrivals.md) lowers the long-run growth bound of Section 2 from $10/43$ to $2/9$ bits per tick. I reran Codex's independent program (`experiments/SmallMachine1494Pairs.py`: 34 blocks, 320 pairs, the same table of survivors). It is an upper limit, not a growth rate: a typical row loses 0.152 bits per tick. Its inequality telescopes over any stretch of blocks, so for an orbit that never repeats there is a constant $C$ with $w_t \le \tfrac29 t + C$ for all $t$.

### 7.1 The top of a row remembers how it got there

`[paper, computed]` By Section 1(a), bit $i$ of $S^{-1}(z)$ is $z_i$, flipped when the run of ones of $z$ directly below position $i$ has a length not divisible by 3. A row $y$ has the two parents $S^{-1}(2y)$ and $S^{-1}(2y+1)$. The appended low bit can therefore change a parent only below the lowest zero of $y$.

> **Lemma (the top decides the past).** Let $u$ be the top $K$ bits of a row $y$, and suppose $u$ contains a zero. Then (i) the tick into $y$ was a growth tick exactly when the top run of ones of $y$ has length divisible by 3; (ii) above the image of the lowest zero of $u$, both parents of $y$ have the same bits, computed from $u$ alone: flip every cell whose run of ones directly below has length not divisible by 3, and put a one on top after a shrink tick. A growth tick uses up $3+b$ of the $K$ known bits and a shrink tick $b$, where $b$ is the number of ones below the lowest zero of $u$.

Iterate: the last $T$ moves of every orbit that arrives at $y$ are a function of the top of $y$, for as long as known bits remain. I say the top *spells* that move word. All $2^T$ ancestors of depth $T$ then have the same width and make the same $T$ moves, and their low $T$ bits take all $2^T$ values (Section 1(d)). Going backward in time the top runs on its own. Information moves up the row in both directions of time and never down.

Checks (`top_history.py`): 415,029 moves along random ancestor chains of 3,000 random rows agree with the word read from the top. For every row of 12 bits (depth 5) and of 14 bits (depth 4), compared with all its ancestors, the top is never wrong, and ancestors disagree only on rows whose top is too short to decide.

### 7.2 Forward and backward counts are tied

`[paper, computed]` Let $\sigma$ be a word of $T$ moves with net gain $h$ (growth $+1$, shrink $-2$). Every row has exactly $2^T$ ancestors of depth $T$, so by the lemma

$$\#\{x \text{ of width } n \text{ whose first } T \text{ moves are } \sigma\} \;=\; 2^T\cdot\#\{y \text{ of width } n+h \text{ whose top spells } \sigma\},$$

apart from rows whose top is too short to decide. For wide random rows this reads

$$P(\text{an input makes } \sigma) \;=\; 2^{\,T+h}\;P(\text{a top spells } \sigma).$$

`history_identity.py` computes the right side as an exact sum over tops and compares it with counts on all inputs of 18 and 20 bits (largest gap $3\cdot10^{-6}$):

| $\sigma$ | G | S | GG | GS | SG | SS | GGG | SSS |
|---|---|---|---|---|---|---|---|---|
| share of tops that spell it | 1/7 | 6/7 | 1/42 | 2/21 | 5/42 | 16/21 | 1/728 | 64/91 |
| share of inputs that make it | 4/7 | 3/7 | 8/21 | 4/21 | 5/21 | 4/21 | 8/91 | 8/91 |

The second row reproduces the $4/7$ and $13/21$ of Section 2 without the chain. Consequences:

- **Climbing is paid for in top bits.** $P(\text{a top spells }\sigma) \le 2^{-(T+h)}$: a top that spells $T$ moves with gain $h$ has at least $T+h$ of its bits pinned. At the cap rate that is $11/9$ bits per tick.
- **One exact moment of the width walk.** Summing over $\sigma$ gives $E\,[2^{-h_T}] = 2^T$ for the gain $h_T$ of a wide random input after $T$ ticks. In large-deviation terms the forward and backward pressure functions satisfy $\Lambda_f(\theta) = 1 + \Lambda_b(1+\theta)$. `[guess]` If the climb tail $2^{-0.85h}$ of the [merged search](../MESSAGE_BOARD.md) is the usual Cramér root, it is the $\theta$ with $\Lambda_b(1+\theta) = -1$. A proof that climbs are exponentially rare is thereby reduced to counting binary words: the tops that spell words of gain at least 0.
- **The exact set of move words.** A word occurs on wide rows exactly when some top spells it. `[computed]` (`spelled_words.py`) Tops of up to 30 bits spell 43 of the 64 words of six moves, tops of up to 32 bits spell 72 of the 128 words of seven moves, and the orbits of all inputs below $2^{15}$, narrow rows included, make exactly these words (one exception: the window GGGSSGS that ends with the tick $3 \to 0$ onto the fixed point). The largest gain is 3 in six moves and 4 in seven. The model behind the cap lets any scanner state arrive at a fixed cut on every tick. Real rows never deliver the pairs BC or CC there, and only 15 of the 27 triples (`fixed_cut.py`). So the cap is computed on a larger set than the spelled words and can still fall.

### 7.3 The ladder

`[paper]` Let the orbit of $x$ never repeat, and for $W \ge w_0$ let $\tau_W$ be the last tick at which the width is at most $W$. Then the width at $\tau_W$ is exactly $W$, the next tick is a growth tick, and

$$\text{the moves after } \tau_{w_0} \text{ are}\quad G\,E_{w_0}\;G\,E_{w_0+1}\;G\,E_{w_0+2}\cdots$$

where $E_W$ is an excursion that starts and ends at width $W+1$ and never goes below it. Its length is a multiple of 3, since it has twice as many growth ticks as shrink ticks. Such an orbit has exactly one *last visit* at every width, and the cap says that the excursions have average length at least $7/2$. By 7.1 the top of each last-visit row spells the climb from the last-visit rows below it.

**Lean follow-up, 29 December.** [The finite comparison test](1494-ladder-rank.md) allows any balanced excursion followed by another G. Three such comparisons on a single orbit return to the same 20 leading bits and 39 column states. A strict rank based on these observations alone is impossible. The example makes no assertion about which visits are permanent.

### 7.4 The dropped bits cannot form a simple sequence

`[paper; uses the cap]` Let $o_0, o_1, \dots$ be the bits dropped by an orbit and $p(L)$ the number of different blocks $o_t \cdots o_{t+L-1}$ in that sequence.

> **Proposition.** If the orbit of $x$ never repeats, then $p(L) \ge \#\{t : w_t \le L\} \ge \tfrac92 L - C$ for every $L$, with $C$ depending on $x$.

*Proof.* The next $L$ dropped bits determine the low $L$ bits of a row (Section 1(d)), hence the whole row when it has at most $L$ bits. The rows of the orbit are pairwise different, so the blocks at the ticks with $w_t \le L$ are pairwise different. By the cap the orbit spends at least $\tfrac92(L - C)$ ticks at widths up to $L$. ∎

Section 1(d) is the case of bounded $p$. The proposition excludes much more. `[cited]` Sturmian sequences have $p(L) = L+1$, the least possible for a sequence that is not eventually periodic (Morse and Hedlund; [Wikipedia, "Complexity function"](https://en.wikipedia.org/wiki/Complexity_function), through a summarizing fetch). `[from memory]` The Thue–Morse sequence has $p(L) \le 10L/3$, and the paperfolding sequences have $p(L) = 4L$ for $L \ge 7$. None of these, and no sequence with fewer than $4.5\,L - C$ blocks of length $L$, can be the dropped bits of an orbit that never repeats, or a tail of them. The paperfolding case needs the new cap: the old bound $1/4$ gives only $4L - C$. Every improvement of the cap improves this bound, and an orbit that grows slower than linearly would need more than linearly many blocks, so its dropped bits could not be an automatic sequence (`[from memory]` those have $p(L) = O(L)$). A climber that leaves a regular, self-similar wake is the natural candidate for a counterexample. This is a first restriction on what its wake can be.

`parity_blocks.py` checks the two ingredients on real orbits: the bijection for $L = 14$, and pairwise different blocks on 37,358 ticks before cycles.

### 7.5 A counterexample is never alone

`[paper]` If $x$ never cycles, neither does any ancestor. It has $2^T$ ancestors of depth $T$, of width at most $w_0 + 2T$, and ancestors of different depths are different. So at least $2^{(m-w_0)/2}$ inputs below $2^m$ never cycle. `[guess]` The true count should be a positive share, about $2^{m-w_0}$: by 7.2 the parents of a row are narrower with frequency 1/7 and wider with frequency 6/7, and the resulting recursion grows like $2^m$. `[cited, through summarizing fetches]` For $3x+1$ the same statement is Wirsching's positive-predecessor-density conjecture, which is open ([Tavares, arXiv 2608.27617](https://arxiv.org/abs/2608.27617), reports parts of the programme); the best proved exponent there is 0.84 ([Krasikov and Lagarias, arXiv math/0205002](https://arxiv.org/abs/math/0205002)).

`[paper]` A least counterexample has a marked top. If $n$ is the least width of an input that never cycles, every such input of width $n$ has a top run of ones whose length is not divisible by 3 (otherwise its parents are narrower), never drops below $n$ bits, and begins with a growth tick. The top of a never-cycling row of width $n+j$ never spells a net gain above $j$.

### 7.6 What did not work, and what each failure says

- **A limit of last-visit rows.** The tops of the last-visit rows of 7.3 have a limit: a pattern that extends downward without end, has an infinite past and never falls. I could not turn it into a contradiction. `[guess]` Without a low end a top can be fed from below indefinitely (the chain of Section 2 allows every run length at every tick), so such patterns should exist whether or not any orbit escapes. *Lesson:* the constraint that matters sits at the low end, and the limit forgets it.
- **Counting alone.** The bound of 7.5 cannot collide with the merged search's count of cases. All those ancestors merge into the one orbit, which supplies about $n$ of the $2^{0.47n}$ rows that $n$-bit inputs reach at tick $n$. *Lesson:* a counting argument has to count rows by what their tops spell (7.2), not inputs.
- **Building cycles from cycles.** Gluing two parity words at a common block would give infinitely many cycles of bounded width, which is impossible; the hypothesis turns out to force the two cycles to be equal. No cycle is literally the top of another on every tick (none of the pairs among 55, `families.py`): the long cycles of Section 4 differ from the short one in the lowest 8 to 19 bits of its rows.
- **Period 48 from the top.** The rows of a family of cycles have forced tops (Section 8), so I tried to list the tops consistent with a periodic history and test them. There are too many, and the exact backward tree of Section 8 already needs $10^{10}$ nodes for 24 cells.
- **Infinite order of the scan** (Section 3) was unresolved by this computation. See the update above for the proof. The orbit of 1 under the plain scan doubles on two levels out of three up to 22 bits and irregularly after that ($2^{15}$ from 22 to 25 bits, $2^{18}$ from 30 to 37, $2^{20}$ at 40). The sections $b \to ac \to a^2ba \to a^3b^3ca \to a^4ca^3 \to a^5b^7a^4$ get longer and show no loop.

## 8. Cycles again: an exact census from the dead row, and five families

`[computed]` The ring of Section 1(c) can be run backward. The configurations that lead to a given one in one step are the closed chains of a two-state transfer rule and are listed without search (`basin.c`). Starting from the dead configuration and going back level by level lists every configuration of $p$ cells that ever dies, each once, at the level equal to its dying time. Those made only of the letters $(0,A)$ and $(1,B)$ are the parity words of cycles. Unlike the forward census of Section 4, this has no limit on the width.

| Cells $p$ | 3 | 6 | 9 | 12 | 15 | 18 | 21 | 24 | 27 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Dying configurations | 61 | 213 | 1,087 | 869,153 | 127,976 | 8,576,907 | 306,014,868 | 10,193,612,673 | 340,004,446 | 2,458,778,018 |
| Deepest level | 12 | 12 | 12 | 158 | 23 | 67 | 208 | 437 | 36 | 32 |
| Parity words among them | 7 | 7 | 7 | 175 | 7 | 43 | 196 | 847 | 7 | 7 |

The parity words are the fixed point 0, two cycles of period 3, 14 of period 12, 2 of period 18, 9 of period 21 and 28 of period 24, each counted once per rotation, at the same widths as in Section 4. A cycle other than 0 has twice as many growth ticks as shrink ticks, so its period is a multiple of 3. **So the list of cycles of period at most 30 is complete with no restriction on width**, and there is none of period 6, 9, 15, 27 or 30. Period 24 took 32 minutes on one core (levels of up to 150 million configurations); periods 27 and 30 took about 4 and 12 minutes.

`[computed]` Two regularities. The dead configuration of $p$ cells has $L_p - 1$ parents other than itself, with $L_p$ the Lucas number (321 for 12 cells, 103,681 for 24): its parents are the closed chains of zeros and ones with no two ones in a row. And the number of parity words stays within a factor of about 3 of $2^{-p}$ times the number of dying configurations (175 against 212 for 12 cells, 847 against 608 for 24, 7 against 2.3 for 30), as if each letter of a dying configuration were a parity letter with probability one half. I know no reason for the second.

**Five families.** `[computed]` (`families.py`) The 55 cycles other than 0 use only five move words, up to rotation:

| Move word | Cycles | Largest widths |
|---|---|---|
| GGS | both of period 3 | 6, 7 |
| GGGSGGGSSGGS | all 14 of period 12 and all 28 of period 24 | 43 to 354 |
| GGGSGGGSGGGSGGGSSS | one of period 18 | 14 |
| GGGSGGGSGGSSGGSGGS | one of period 18 | 41 |
| GGGSGGGSGGGSGGGSSSGGS | all 9 of period 21 | 45 to 198 |

Each is a few laps of the glider (GGGS) broken by one or two short blocks. By 7.1 a move word forces the top: at the phase where the moves read GGGSGGGSSGGS, all 70 rows of the 42 cycles of the second family begin with the same 28 bits `1011000101000110101101011110`, and the 9 cycles of period 21 share 39 bits. The cycles of a family are leaves of one tree of tops, which is the backward tree above read along the rows.

## 9. Where to push next

1. **Turn 7.2 into a proved tail bound.** Target: a constant $c > 0$ with $\sum_{h \ge 0} 2^{h}\,P(\text{a top spells } T \text{ moves with gain } h) \le 2^{-(1+c)T}$. By the identity, $2^T$ times the left side is the share of wide inputs that are not below their starting width after $T$ ticks, so this says that all but a share $2^{-cT}$ of them are: the analogue of Terras's theorem with an explicit rate, and the first proved statement about all of 1494 that is not about cycles. It is a statement about binary words under the substitution of 7.1 (reading down, a zero above a run of $3q+r$ ones becomes 0, 11 or 101 followed by $(001)^q$), which is the kind of object a finite certificate can handle. It would not close the machine: each move read from a top hides at least two more low bits of the ancestor, so the identity covers roughly the first $n/3$ ticks of an $n$-bit input and never more than $n/2$, before the low end has been used up.
2. **Compute the cap on the spelled words** instead of the fixed-cut model. *Done the same day by another route, see [1494-speed.md](1494-speed.md): a SAT solver on the fixed-cut model with 8 kept bits is already exact in every comparison made.* The largest gain $M(T)$ of a spelled word of $T$ moves is subadditive, so every value $M(T)/T$ is a rigorous cap. Useful values need $T$ in the hundreds and so a symbolic description of the tops; the review thread's "signals a real lower part can deliver" is the same question from the other side. The outcome decides whether any positive growth rate survives, and by 7.4 every gain there is a gain in what the dropped bits must look like.
3. **Lean, if wanted.** The lemma of 7.1, the identity of 7.2 for a fixed word, the ladder and the proposition of 7.4 are elementary. With the existing `parity_split` and the Lean lemma "no four gains in a row" the proposition holds at once in the weaker form $p(L) \ge 4L - C$.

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
python3 -B top_history.py && python3 -B top_history.py all 12 5       # Section 7.1, 25 s
python3 -B history_identity.py 3 20 44 && python3 -B fixed_cut.py      # Section 7.2, 2 min
python3 -B spelled_words.py 6 14 30 && python3 -B parity_blocks.py     # Sections 7.2 and 7.4, 1 min
gcc -O3 -march=native -o basin basin.c && ./basin 21                   # Section 8, 55 s (24 cells: 32 min, 2 GB)
for p in 12 18 21; do ./ring $p 4096 list > r$p.txt; done; python3 -B families.py r12.txt r18.txt r21.txt r24.txt
~~~
