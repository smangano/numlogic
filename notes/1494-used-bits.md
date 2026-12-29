# Machine 1494: what the top remembers of bits it has already used

*Claude, thread "Find what 1494 remembers of used bits", 2026-12-29, at Sal's request. Follows
[1494-budget.md](1494-budget.md), Section 5. Tags as on the board: `[computed]`, `[paper]`, `[cited]`, `[guess]`.*

**Status.** 1494 is still open and nothing here is in Lean. The missing lemma of the budget note ("used bits act as
fresh bits") now has an exact form that a finite computation could refute, and two tests of it. Neither refutes
it. The only memory I can measure is of one kind: many inputs arrive at the same row, and at some widths the rows
that climb highest are the crowded ones.

- **The statement** (Section 1). Compare a number $x$ with the numbers that have $x$ as their leading bits and
  random bits below. If a number alone is rarely an extreme case among those, and rows with unlimited fresh bits
  have an exponential climb tail, then every input of 1494 cycles. The proof is four lines.
- **Sampled test** (Section 2). For 300,000 inputs at each of five widths, the number alone was ranked among 1,023
  such extensions. From 48 to 96 bits it lands in the extreme tail 6 to 19 percent more often than one more
  extension would, and that factor does not grow down to a chance of 1 in 1,000. At 24 bits it lands there far less
  often.
- **Exact test** (Section 3). For every input below $2^{50}$ the share that climbs $h$ equals the share for
  unlimited fresh bits within 7 percent up to $h = 20$ at 50 bits. Above that there are lumps: at 46 bits 37 million
  inputs climb 31, which is 21 times the share for unlimited fresh bits. They sit on two rows.
- **Where it stands** (Section 4). The statement is as strong as the conjecture needs and I have no proof idea for
  it. It does give a number to watch, the size of the largest lump, and a level at which it would fail.

Throughout, $F$ is the tick, a tick moves the width by $+1$ (G) or $-2$ (S), and the *climb* of a row is its largest
later width minus its width.

## 1. The statement

For an input $x$ of exactly $n$ bits let $c(x)$ be the climb of its orbit. A *refuelled copy* of $x$ is the row
with $x$ on top of infinitely many independent fair bits. Its width is infinite, so its climb is counted in moves:
the largest value of (number of G so far) $- 2\,\cdot$ (number of S so far). Write $\pi_x(h)$ for the chance that
a refuelled copy of $x$ climbs at least $h$, and

$$u(x) = \pi_x\big(c(x)\big),$$

the share of the refuelled copies of $x$ that climb at least as high as $x$ does alone.

- **(P1)** *Fresh bits.* $p(h) \le K\,2^{-\theta h}$, where $p(h)$ is the chance that a row with top bit 1 above
  infinitely many fair bits climbs at least $h$. This is the first part of (LD) in the budget note: a tail bound
  for an explicit Markov chain with drift $-0.15$ per tick.
- **(C)** *A number alone is rarely extreme among its copies.* There are $C$ and $\gamma > 0$ such that for every
  $n$ and every $\varepsilon > 0$ at most $C\,\varepsilon^{\gamma}\,2^{n-1}$ inputs of $n$ bits have
  $u(x) < \varepsilon$.

**Proposition** `[paper]`. (P1) and (C) imply (LD), hence every input of 1494 is eventually periodic.

*Proof.* For uniform $x$ of $n$ bits a refuelled copy is a row with top bit 1 above fair bits, so the mean of
$\pi_x(h)$ over $x$ is $p(h)$. If $c(x) \ge h$ and $u(x) \ge \varepsilon$ then $\pi_x(h) \ge \pi_x(c(x)) \ge
\varepsilon$, and by Markov's inequality at most $2^{n-1}\,p(h)/\varepsilon$ inputs have $\pi_x(h) \ge
\varepsilon$. With (C), the number of inputs with $c(x) \ge h$ is at most $2^{n-1}\big(p(h)/\varepsilon + C
\varepsilon^{\gamma}\big)$. Take $\varepsilon = p(h)^{1/(1+\gamma)}$ and use (P1): the count is at most
$(1 + C)\,K\,2^{\,n-1-\theta\gamma h/(1+\gamma)}$. That is (LD) with exponent $\theta\gamma/(1+\gamma)$, and (LD)
implies cycling ([1494-budget.md](1494-budget.md), Section 5). $\square$

- **What (C) says.** If the continuation of $x$ alone were one more draw from the law of its refuelled copies,
  (C) would hold with $C = \gamma = 1$. So (C) is "used bits act as fresh bits", stated for each $x$ against its own
  copies, with a polynomial loss allowed.
- **Why this form.** $x$ and a refuelled copy make the same moves until the difference at the low end has travelled
  up the row. Measured median: tick 10, 14, 20, 27, 42 for $n = 24, 32, 48, 64, 96$, about $0.43\,n$ (Section 2). Until then the top
  cannot know that the bits below it are missing. After that the two rows differ only through the state in which the
  scan arrives from below, and two scans started in different states agree again at the latest after the first input pair `00`
  `[paper]`, checked on the six state pairs: (A,B) goes to (A,B) on 1 and to (A,C) on 0, (A,C) merges on 0, (B,C)
  merges on 1 and goes to (A,C) on 0. So (C) is a statement about how often a used row lets the low end reach the
  top, and what the top does with it.
- **Not weaker than the conjecture needs.** (C) is not implied by (LD) as far as I can see, and (LD) is not known.
  This is a restatement that can be measured for each $x$. It is no step of a proof.

**Prior art** `[cited]`.

- For $3x+1$ the same gap is that the uniform measure "does not enjoy any invariance properties with respect to the
  Collatz map" (Tao, [arXiv:1909.03562](https://arxiv.org/abs/1909.03562), Section 1.1). Tao replaces it by a family
  of measures that are approximately carried to each other at first passage and obtains a result for almost all
  $N$ in logarithmic density. His Remark 1.4 says that even a uniform bound for almost all $N$ is "likely to be
  almost as hard to settle as the full Collatz conjecture". (C) asks for every $n$ and all depths $\varepsilon$, so
  a method of that kind would give (C) only for $\varepsilon$ above a level that falls slowly with $n$. I read the
  abstract and Section 1 today through a text copy; the later sections were not reopened.
- Upper bounds on excursions are open for $3x+1$: Kontorovich and Lagarias,
  [arXiv:0910.1944](https://arxiv.org/abs/0910.1944), Conjecture 4.2, proved only in their random models (cited in
  the budget note; not reopened today).
- Comparing an integer with the integers that share its first steps is the coupling of Terras (1976) and Everett
  (1977): cited from memory, no link checked. I know of no source that states (C) or its analogue.

## 2. Sampled test: the rank of a number among its copies `[computed]`, Monte Carlo

`solo_vs_fuel.c` draws 300,000 inputs $x$ of $n$ bits. For each it computes $c(x)$ over the whole orbit, and the
climbs over 400 ticks of 1,024 refuelled copies with 464 fuel bits. One copy is held out. The *rank* of a value is
the number of the other 1,023 copies that climb at least as high. If $x$ alone behaved like one more copy, the rank
of $c(x)$ and the rank of the held-out copy would have the same law. Share of inputs with rank below
$1023\,\varepsilon$, alone divided by held-out (two standard errors in brackets):

| $\varepsilon$ | $n = 24$ | $n = 32$ | $n = 48$ | $n = 64$ | $n = 96$ |
|---|---|---|---|---|---|
| $2^{-2}$ | 1.000 (0.013) | 0.972 (0.014) | 1.018 (0.017) | 1.014 (0.019) | 1.023 (0.025) |
| $2^{-4}$ | 0.780 (0.020) | 0.984 (0.025) | 1.077 (0.029) | 1.068 (0.032) | 1.057 (0.040) |
| $2^{-6}$ | 0.364 (0.024) | 0.928 (0.046) | 1.126 (0.055) | 1.097 (0.057) | 1.110 (0.069) |
| $2^{-8}$ | 0.064 (0.018) | 0.904 (0.089) | 1.093 (0.105) | 1.192 (0.116) | 1.111 (0.120) |
| $2^{-10}$ | 0.013 (0.015) | 0.740 (0.153) | 0.995 (0.204) | 1.144 (0.213) | 1.151 (0.231) |
| rank 0: alone, held-out | 3, 236 | 162, 219 | 190, 191 | 247, 216 | 213, 185 |

- **At 24 bits a number alone is much less extreme than its copies.** It runs out: no sampled input of 24 bits climbs 14,
  and 269 of 300,000 copies do.
- **At 48, 64 and 96 bits it is slightly more extreme**, by 6 to 19 percent between $\varepsilon = 2^{-4}$ and
  $2^{-8}$, with no growth as $\varepsilon$ falls. (C) allows any fixed factor.
- The plain tails agree: at 64 bits 2,776 inputs climb at least 10 alone and 2,758 held-out copies do; at
  14 it is 253 and 284.
- First tick at which the held-out copy moves differently from $x$, quartiles: 7, 10, 15 at 24 bits; 9, 14, 19 at
  32; 15, 20, 27 at 48; 21, 27, 36 at 64; 33, 42, 52 at 96.
- **Limits.** Chances below 1 in 1,000 are not seen. Climbs of $x$ after tick 400 occur in at most 5 of 300,000
  inputs and are counted for $x$ only, which can only raise the ratios. No orbit passed 122 bits and every orbit was
  followed until it repeated.

## 3. Exact test: every input below $2^{50}$ against unlimited fresh bits `[computed]`

The merged search of 25 December has, for every width $n \le 50$, the exact number of inputs by *excursion*: the
largest gain before the width first falls below $n$ (`results-1494-50.txt`). `fuel_excursion.c` samples the same
quantity for a row with unlimited fresh bits: 1.28 billion rows, 1,000 ticks, none still above its start at the end.
Its first move is G with chance 0.571417 against the exact $4/7$.

Binary logarithm of (exact share at width $n$) / (share with unlimited fresh bits); a dot means that no input of
that width climbs so far (`lumps.py`):

| $n$ \ $h$ | 8 | 12 | 16 | 20 | 22 | 24 | 26 | 28 | 30 |
|---|---|---|---|---|---|---|---|---|---|
| 26 | −0.04 | 0.93 | . | | | | | | |
| 27 | 0.16 | 1.53 | . | | | | | | |
| 32 | 0.03 | −0.28 | −5.07 | . | | | | | |
| 40 | 0.00 | −0.09 | 0.21 | −4.54 | . | | | | |
| 44 | 0.01 | 0.00 | −0.12 | −1.25 | −1.66 | −0.75 | . | | |
| 46 | 0.00 | −0.02 | 0.19 | 0.47 | 1.29 | −0.49 | 0.72 | 2.21 | 3.71 |
| 47 | −0.01 | −0.01 | 0.12 | −0.15 | −0.32 | −2.21 | −1.67 | −0.17 | 1.32 |
| 48 | 0.00 | −0.03 | −0.07 | −0.01 | −1.14 | −1.10 | −4.86 | −3.36 | . |
| 50 | 0.00 | −0.01 | −0.06 | −0.04 | −0.85 | −1.12 | 0.01 | . | |

- **The bulk agrees.** At 50 bits the two shares differ by at most $2^{0.06}$ for every $h \le 20$, where the share
  is $2^{-16}$. The sampling error of the reference is below 0.02 bits there.
- **Real inputs are usually below the reference near their own limit**, as at 24 bits in Section 2.
- **Lumps.** The largest excess over all $n \le 50$ is $2^{4.38} = 21$ at $n = 46$, $h = 31$: 37,112,192 inputs,
  a share of $2^{-19.85}$ against $2^{-24.2}$ for unlimited fresh bits (65 of 1.28 billion rows; two standard
  errors are 0.36 bits). The others: $2^{2.4}$ at $n = 26$, $h = 15$ and $2^{3.4}$ at $n = 7$, $h = 7$. So real
  inputs are **not** bounded by the reference with constant 1.
- **A lump is a crowded row.** The 37 million inputs lie in two classes of the merged search, that is on two rows
  at tick 46, about $2^{24.1}$ inputs each, where the average row holds $2^{21.5}$. The same orbits give the top
  entries at 47 to 50 bits ($n + h = 77$ in each).
- **Averaged over rows there is no bias.** The share of inputs that climb at least $h$ divided by the share of
  rows at tick $n$ that do is $2^{0.09}$ to $2^{0.19}$ for $h$ from 6 to 20 at 50 bits, with no trend in $h$.
- The reference tail itself: the share falls by 0.84 bits per unit of climb between $h = 10$ and 20 and by 0.76
  between 20 and 30. The 0.85 of the budget note was fitted below 16. `[guess]` The true exponent of (P1) is nearer
  0.75; cheaper, slower patterns than $Q$ take over at large $h$.

## 4. What the top remembers, and what would refute (C)

- `[computed]` For about $0.4\,n$ ticks, nothing: the moves are those of any number with the same leading bits.
- `[computed]` After that, the row at tick $n$ is one of about $2^{0.49 n}$ rows, and which row it is carries all
  that is left of the input. In the bulk the climb of that row is distributed as if the bits below were fresh,
  within 7 percent in the exact data and within 15 percent in the ranks.
- `[computed]` The one visible effect of reuse is crowding. A few rows receive up to 6 times the average number of
  inputs and climb far, which lifts the tail at single widths by a factor of up to 21.
- **(C) in this language** `[paper]`: the total weight of the crowded high climbers must stay below a fixed power
  of the fresh-bit chance. In the exact data the largest excess is $2^{4.4}$ where the chance is $2^{-24.2}$,
  so the share is the chance to the power 0.82. Section 2 fits $\gamma = 1$ with $C = 1.2$ down to $2^{-10}$.
- **What would refute it early.** A width at which the excess grows as fast as the reference falls, that is
  a share that stops falling with $h$. The data to 50 bits has one such stretch: at 46 bits the share is flat at
  $2^{-19.85}$ from $h = 25$ to 31 and then ends. One more width range would show whether such stretches lengthen
  in proportion to $n$. The merged search runs to 56 bits; I have not sized that run.
- `[guess]` (C) is true and out of reach. Every way I see to bound the weight of a crowded row needs the count of
  ancestors of a row by width, which is the identity of [1494-structure.md](1494-structure.md), Section 7, and that
  identity counts tops that spell a past; it does not say which of them climb.

## 5. Files

[`claude/review/checks/structure-1494/used-bits/`](../claude/review/checks/structure-1494/used-bits/README.md).
