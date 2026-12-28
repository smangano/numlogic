# Which powers of two can return in a single pair of parity runs?

**Theorem for 11286.** Let $n\ge1$. If the cycle through $2^n$ exists and its parity word around the least period consists of one nonempty run of even terms and one nonempty run of odd terms, then $n=3$. Conversely $8\to12\to18\to27\to8$ has exactly this form. The argument below uses a finite [Python check](../experiments/SmallMachine11286PowerCycles.py) on small blocks. No bound on the unknown period is assumed.

**For 11 and 16.** These are consecutive points of the same orbit. The complete parity runs on the two sides of the even block beginning at 16 are visible directly.

$$
30\to \underbrace{29\to11}_{2\ \mathrm{odd}}
\to\underbrace{16\to24\to36\to54}_{4\ \mathrm{even}}
\to\underbrace{17\to25\to37\to55}_{4\ \mathrm{odd}}
\to74 .
$$

So this block cannot simply repeat. The theorem makes the corresponding exclusion uniform in the exponent, with one exception. It does **not** exclude a return after several pairs of runs. For example, 4 belongs to a cycle of length 13 with several runs.

## Reading the scanner

Write $A,B,C$ for the full scans from the three states in the [table](11286-boundary-cycles.md#why-a-boundary-gives-a-finite-search). The actual tick is $F(x)=\lfloor A(x)/2\rfloor$. The rules give

$$
\begin{aligned}
 A(2x)&=2A(x), & A(2x+1)&=1+2B(x),\\
 B(2x)&=1+2A(x), & B(2x+1)&=2C(x),\\
 C(2x)&=2B(x), & C(2x+1)&=1+2A(x).
\end{aligned}
$$

Each raw scan permutes the low $j$ bits for every $j$, since each state emits different bits on the two inputs. For finite integers, the image of $A$ consists of precisely the even Hamming weights, and the image of $B$ consists of the odd weights. Indeed, give state A label 0 and states B and C label 1. A transition changes the label exactly when it emits 1. Decoding a prescribed output ends in A at its last bit precisely when the initial label matches the parity of the number of ones. The continuation on zeros is then silent. This is also the [Lean image theorem](../lean/SmallMachinePermutation.lean#L51-L89). In particular $F$ is a permutation, so it makes sense to examine predecessors.

An odd number has an odd successor precisely when it has the form $1+4a$. In this case $F(1+4a)=1+2A(a)$. An even number satisfies $F(2a)=A(a)$. The latter scan preserves the number of trailing zeros. Thus $2^n$ begins a run of **exactly** $n$ even terms. Its predecessor must be odd since $2^n$ has odd Hamming weight. The next two values starting at tick $n$ are

$$
F^n(2^n)=A^n(1)=1+2B^n(0),\qquad
F^{n+1}(2^n)=B^{n+1}(0).
$$

Here a superscript on a function denotes iteration.

## The following odd run

We need the exact number of trailing zeros in $B^m(0)$ for $m>0$. The answer is zero when $m$ is odd and $1+v_2(m)$ when $m$ is even. Here $v_2$ counts factors of two.

To prove this, count modulo two how many of the $2^j$ inputs of length $j$ take each starting scanner to a state that flips the next input bit. Only B flips. The vector of counts, indexed by starting state, is $(0,1,0)$ for $j=0$. The recurrence
$(a,b,c)\mapsto(a+b,a+c,b+a)$ modulo two gives $(1,0,1)$ at every later level. For $D=B\circ A$ the flip counts add modulo two because $A$ permutes the length-$j$ words. Thus $D$ flips the next bit on an odd number of prefixes at each length. By induction it has a single cycle modulo $2^j$. At length zero this is trivial. Going once around the cycle changes the next bit, so passing to one more bit doubles the period.

Now $B$ toggles the low bit, and $B^2(4u)=4D(u)$. Hence $B^{2j}(0)=4D^j(0)$, with $D^j(0)$ divisible by $2^s$ exactly when $2^s$ divides $j$. This proves the formula.

For an odd value $1+2u$ with $u>0$, the run of odds starting there has length $1+v_2(u)$ by the rule for $1+4a$ above. Consequently the run of odds immediately following the $n$ even terms has length

$$
t(n)=\begin{cases}1 & n\ \text{odd},\\ 2+v_2(n)& n\ \text{even}.\end{cases}
$$

A cycle of the stated form requires return at tick $n+t(n)$, and the preceding odd run must also have length $t(n)$.

### Odd exponents

For odd $n$, return would give $B^{n+1}(0)=2^n$. Write $n+1=2j$. The valuation formula forces $2j-1=2+v_2(j)$. Since $v_2(j)\le j-1$, this implies $j\le2$. Only $j=2$ works and it gives the listed cycle.

## The preceding odd run for even exponents

Assume $n$ is even and put $r=v_2(n)$. The predecessor of $2^n$ is $1+2u_n$, where $u_n=(2^n-1)/3$. Indeed $B(4a+1)=4B(a)$ and $B(0)=1$, while $u_n$ consists of $n/2$ copies of the low-first word `10`. To have another odd predecessor of $1+2u_n$ one must decode $u_n$ under $A$, by $F(1+4a)=1+2A(a)$. The resulting predecessor is $1+2(2a)$. Since $A$ commutes with doubling and preserves trailing zeros, the preceding odd run has length at least $1+m$ exactly when $A^{-m}(u_n)$ exists.

### A block recurrence that handles unbounded exponents

Start with $N_0=2$ and $z_0=1$. For each step take the current block of $N_m$ bits representing $z_m$, retaining all its high padding zeros. If its weight is odd, concatenate two copies. If its weight is even, use one copy. Set $N_{m+1}$ to the resulting length and decode this new block under $A$ to obtain $z_{m+1}$.

Then $A^{-m}(u_n)$ exists exactly when $N_m$ divides $n$, and equals $n/N_m$ copies of $z_m$ when it exists. The induction starts with the displayed form of $u_n$. At each stage the total weight must be even, so an odd-weight block requires an even number of copies. Every decoded block of even output weight ends in A. Therefore single blocks or pairs decode independently, including any padding.

The first eleven blocks including initialization give

| $m$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $N_m$ | 2 | 4 | 8 | 16 | 16 | 16 | 32 | 64 | 128 | 256 | 256 |
| Ones in $z_m$ | 1 | 3 | 5 | 8 | 6 | 7 | 13 | 27 | 59 | 128 | 130 |

For $r=1,2,3$ the preceding odd run has length $r$, two shorter than required. For $r\ge8$ we have $N_{r+2}\le 2^r$ because $N_{10}=256$ and each step at most doubles the length. Since $N_{r+2}$ is a power of two it divides $n$. The preceding run therefore has length at least $r+3$, too long.

### Equal lengths for the four remaining valuations

For $4\le r\le7$ both odd runs have length $r+2$. Put $n=2^r d$ with $d$ odd and write $B^n(0)=2^{r+1}a$. The first odd term $1+2B^n(0)$ becomes $1+2A^{r+1}(a)$ after $r+1$ further ticks. Return on the following tick requires $A^{r+1}(a)=u_n$. By the recurrence this forces

$$
B^n(0)=X_d=2^{r+1}\sum_{i=0}^{d-1} z_{r+1}\,2^{iN},\qquad N=N_{r+1}=2^r .
$$

Yet $X_d$ cannot be decoded even five times under $B$. The finite check counts how many successive decodings are possible for each odd $d$ from 1 through 31, stopping at the first even weight.

| $r$ | One decoding | Two | Three | Four |
|---|---:|---:|---:|---:|
| 4 | 8 | 4 | 2 | 2 |
| 5 | 8 | 4 | 4 | 0 |
| 6 | 8 | 8 | 0 | 0 |
| 7 | 16 | 0 | 0 | 0 |

To see why this suffices for every odd $d$, write $d=d_0+32j$ with $1\le d_0\le31$. Above the first $r+1+d_0N$ bits of $X_d$ are $32j$ more copies of the same block. This upper part can be decoded under $A$ at least five times, since pairing identical copies always gives even weight and halves the number of copies. Its weight is even before each of these five decodings. Therefore at each of the first five tests for $B^{-1}$ the lower block alone determines eligibility. Whenever eligible, the lower block finishes in A and the upper part decodes independently. This proves the table covers all $d$. Since $n\ge16$, the required $n$ decodings are impossible, completing the proof.

## Why escape under one factor does not transfer

Use the [Lean convention](../lean/SmallMachine11286Gray.lean), $F=G\circ R$ where $G(r)=r\mathbin{\mathrm{xor}}\lfloor r/2\rfloor$ and $R$ is the raw scan of 4986. There is a particularly simple inverse of $R$. Read $r$ low first. Within each run of ones, pair successive ones starting at the low end. Flip the bit immediately above each pair, choosing all pairs from the original $r$. This returns $x=R^{-1}(r)$.

To verify the inverse, take $r=G^{-1}(F(x))$. Its bit $r_i$ is the parity of the suffix of $F(x)$ beginning at position $i$. Write $b_i,c_i$ for the indicators of states B and C as the scanner enters position $i$ of $x$. The state label argument gives $r_i=b_{i+1}+c_{i+1}$, which the table identifies as $x_i\mathbin{\mathrm{xor}} c_i$. Also $c_0=c_1=0$ and for $i\ge1$

$$
c_{i+1}=b_i x_i=r_{i-1}r_i(1-c_i).
$$

Indeed when $c_i=0$, $b_i=r_{i-1}$ and $x_i=r_i$. When $c_i=1$, $b_i=0$. This recurrence marks precisely the flips of the pairing rule. Both $F$ and $G$ are bijections of finite integers, hence so is $R$.

The [escape test](11286-escape.md) for $R$ also classifies $R^{-1}$, since the two permutations have the same finite cycles in opposite order.

The [known sixteen-cycle](11286-boundary-cycles.md) through 145594580 and the eight-cycle through 4885336390188373 both consist **entirely** of rows passing this escape test for $R$. The latter example is among [the 45-bit extensions](https://github.com/smangano/numlogic/blob/74e19e6/MESSAGE_BOARD.md#L19593). Thus even persistent membership in the escaping set of $R$ permits a cycle under $F$.

## Replay

Run from the repository root. The script checks the finite table, all 64 decoding cases, the sample paths and the two cycles used to test the factorization.

```sh
python3 -B experiments/SmallMachine11286PowerCycles.py
```
