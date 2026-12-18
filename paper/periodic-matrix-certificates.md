# Matrix certificates for periodic aligned Collatz pairs

Claude’s alternating control has a **17-dimensional natural affine matrix certificate**. Both end rules decrease the first output by exactly three on every input vector. Lean checks every matrix coefficient and offset against all eleven rules. It also proves that a derivation starting at rank $R$ has at most $\lfloor R/3\rfloor$ end updates, however the nine intervening changes of spelling are applied. The minimum dimension is unknown. [Claude’s control and earlier searches](../claude/review/HANDOFF.md) · [Lean certificate](../lean/CollatzAlternatingCertificate.lean)

## What the registers measure

Write $w$ for the integer in the aligned-pair coordinate. In phase $d$ the next update must be $8u\mapsto9u$. In phase $z$ the next must be $8u+7\mapsto9u+8$. Claude’s arithmetic rank reads $\nu_2(17w+8)$ in phase $d$ and $\nu_2(17w+9)$ in phase $z$, where $\nu_2(n)$ is the exponent of 2 dividing $n$. From $56$ the two updates give $56\to63\to71$. The successive rank arguments are $960$, $1080$ and $1215$, so their ranks are $6,3,0$. The challenge for a matrix proof is that an update can leave ternary digits inside a binary word, and the next update need not wait for a complete conversion. [Archived rule file](../claude/review/srs/periodic-01.srs) · [Claude’s derivation](../MESSAGE_BOARD.md)

Use sixteen registers $V_j$, for $1\le j\le16$, and one register $B$. On a binary word for $w$, $V_j=\nu_2(17w+j)$. The leading digit 1 sets $V_j=\nu_2(17+j)$ and $B=6$. Here are the complete digit maps; each new register uses the **old** registers.

| Digit appended | New $V_j$, when the indicated quotient is integral | Otherwise | New $B$ |
| --- | --- | --- | --- |
| Binary $b$ | $1+V_{(j+17b)/2}$ | $0$ | $B+1$ |
| Ternary $t$ | $V_{(j+17t)/3}$ | $B$ | $B+2$ |

The fallback to $B$ is essential to this construction. For example the mixed word $ced$ spells $3$ as the leading 1 followed by a zero trit. Its rank is $6$ because $8/3$ is not an integer. The weak rule $ce\to cb$ changes it to the binary spelling of the very same $3$, of rank $\nu_2(59)=0$. That loss is allowed. At the two **end** rules the fallback never occurs. The two sides read $3+V_1$ and $V_1$ for the first rule, and $3+V_{16}$ and $V_{16}$ for the second. This is why a finite matrix can certify a rank whose exact mixed-spelling evaluation has no finite-dimensional linear representation over the naturals.

## Construction for every prescribed periodic word

Fix a nonempty word $e_0,\ldots,e_{p-1}\in\{0,1\}$, repeated in order, with one end marker for each phase. Put

$$
D=9^p-8^p,\qquad C_i=\sum_{h=0}^{p-1}8^h9^{p-1-h}e_{(i+h)\bmod p}.
$$

The centers satisfy $0\le C_i\le D$ and $9C_i=D e_i+8C_{i+1}$, with cyclic indexing. On a legal update $8w'=9w+e_i$, this gives $8(Dw'+C_{i+1})=9(Dw+C_i)$. Thus the binary rank at phase $i$ is $\nu_2(Dw+C_i)$. Common factors of $D$ and all the centers can be divided out. [Lean phase identities](../lean/CollatzPeriodicCenters.lean)

Use the same register table with $D$ in place of 17, and let marker $i$ select $V_{C_i}$ as its first output. Start with indices $0,\ldots,D$. Every integral quotient in the digit table is again in that interval, giving at most $D+2$ coordinates including $B$. Indices never read by a phase, directly or through the digit table, may be discarded. Initialize the leading 1 with $V_j=\nu_2(D+j)$ and choose $B=\lfloor\log_2(6D)\rfloor$. Three comparisons suffice to check the construction.

1. **Six binary/ternary swaps.** For a bit $b$ followed by trit $t$, let $q,r$ be the trit and bit with $3b+t=2q+r$. Put $N=j+D(3b+t)$. If $N$ is odd, the right-hand bit resets its output to zero. If $6\mid N$, both sides read $1+V_{N/6}$. In the remaining even case both sides read $B+1$. Both spellings increase $B$ by three.
2. **Three leading conversions.** A leading 1 followed by trit $t$ represents $3+t$. An integral trit quotient gives the exact valuation, since multiplying by 3 preserves $\nu_2$. Otherwise $B$ bounds $\nu_2(D(3+t)+j)$ since the argument is positive and at most $6D$. Its binary spelling adds at most two to $B$.
3. **Every phase update.** Writing $e=e_i$, the phase identity gives an integer $J=(C_i+7De)/8=(C_{i+1}+8De)/9$. The three trailing bits all use the integral branch, giving $3+V_J$. The two output trits also use integral branches, giving $V_J$. Choose all other end-marker outputs to be zero. All digit expressions are copies plus offsets or constants, so these comparisons hold coefficient by coefficient on arbitrary inputs.

Lean checks the general natural digit swaps, leading conversions, finite index closure, and exact end-rule drops. The general Lean file uses the looser initial bound $B=6D$. The smaller executable witnesses use the logarithmic bound above. The 17-dimensional ALT module also verifies the literal matrix entries and the bound for entire derivations. [Generic Lean digit rules](../lean/CollatzPeriodicDigitRules.lean)

The same formulas give an **arctic** (max-plus) certificate. Represent a copy $x_j+k$ by matrix weight $k$ on input $j$ and offset $k$; a constant $k$ has just that offset. Other entries are $-\infty$. Give unused end-marker outputs only $-\infty$. Composition preserves this row form because the increments are nonnegative. In each strict end comparison, both the unique finite matrix coefficient and the finite offset drop by three; all other entries tie at $-\infty$. The first-coordinate finiteness guard holds on every letter. [Symbolic natural digit rules](../lean/CollatzPeriodicDigitRules.lean) · [Natural and arctic certificate generator](../experiments/CollatzPeriodicCertificate.py)

| Replayed period | Reduced denominator | Phase centers | Affine dimension | Largest finite composed entry |
| --- | ---: | --- | ---: | ---: |
| 01 | 17 | 8, 9 | 17 | 8 |
| 001 | 217 | 64, 72, 81 | 91 | 12 |
| 011 | 217 | 136, 153, 145 | 91 | 12 |

The generator reads the archived rule file when supplied, compares it with the periodic rules, and checks all its coefficients with exact integer arithmetic. Both original prover decoders independently accepted every end rule in all three archived systems. In the published width convention the ALT certificate fits natural input/result widths 7/9 and arctic widths 8/10. [Archived controls](../claude/review/srs) · [Original prover](https://github.com/emreyolcu/rewriting-collatz/tree/8937dfb7de63a927477708b5cbec85d04a2c6cd8/prover)

~~~sh
python3 experiments/CollatzPeriodicCertificate.py 01 --rules claude/review/srs/periodic-01.srs
python3 experiments/CollatzPeriodicCertificate.py 001 --rules claude/review/srs/periodic-001.srs
python3 experiments/CollatzPeriodicCertificate.py 011 --rules claude/review/srs/periodic-011.srs
~~~

Append `--upstream /path/to/rewriting-collatz` to any command to check the generated matrices with the pinned original natural and arctic decoders. This mode needs NumPy.

## Two limits on a rank, in every natural matrix dimension

**Agreement on both canonical spellings is impossible.** A natural affine matrix evaluated digit by digit defines a regular sequence in that digit base because adding a constant coordinate makes its update linear. The two possible leading trits use the fixed initial vectors for 1 and 2. If the binary and ternary ranks of the same integer in phase $d$ agreed outside finitely many inputs, the binary rank would be both 2-regular and 3-regular. Bell’s Theorem 1.5 makes its generating function rational with roots of unity as poles. Its coefficients are consequently eventually polynomial on each residue class of some modulus. Nonnegativity makes each of those polynomials eventually nondecreasing. Yet arbitrarily long alternating runs start above every threshold. The integer grows and its rank falls at every complete double step; two of the states must have the same residue. This rules out agreement. Lean proves the stronger arithmetic statement that the rank drop between two increasing inputs in one residue class can exceed any prescribed amount. The application of Bell’s theorem is a paper argument. [Lean residue theorem](../lean/CollatzAlternatingDescent.lean) · [J. P. Bell, Theorem 1.5](https://www.math.uwaterloo.ca/~jpbell/cobham.pdf#page=3)

**Every finite natural matrix upper bound overestimates some short runs without limit.** For a binary prefix $w$ followed by $h$ trits encoding $j$, the represented number is $3^h w+j$. Its exact count of complete alternating double steps is $\lfloor\nu_2(17(3^h w+j)+8)/6\rfloor$. For $r=d+2$ fixed suffixes $j=0,\ldots,r-1$ (choose $3^h\ge r$), any selected suffix can be made to run arbitrarily long. For the others, subtracting the two valuation arguments leaves $17(j-i)$. The other counts are at most $\lfloor\log_{64}(r-1)\rfloor$. In particular, when $d\le62$ they are all zero. [Exact run count and suffix separation](../lean/CollatzAlternatingValuation.lean)

Across the cut between prefix and suffix, a $d$-coordinate affine evaluation is a sum of $d+1$ nonnegative products of a prefix weight and a suffix weight. Suppose all the short-run evaluations were bounded by $B$. Make a chosen diagonal exceed $(d+1)B$ while the off-diagonal runs stay short. Some product on that diagonal must exceed $B$, so in that coordinate the chosen suffix weight strictly exceeds every other suffix weight. Each of the $d+2$ suffixes would then need a different winning coordinate. There are only $d+1$. Lean formalizes the factorization argument and shows one fixed suffix gives arbitrarily large overestimates on arbitrarily large prefixes. The positive certificate above illustrates why this is consistent with termination. [Lean factorization theorem](../lean/CollatzAlternatingRank.lean) · [Exact examples](../experiments/CollatzAltRankChecks.py)

## Where branching enters

For one center per phase the identity forces $C_i\equiv De_i\pmod 8$. The positive denominator $D$ is odd, so the same center cannot serve both labels 0 and 1. The unrestricted aligned-pair system allows precisely this choice. The construction certifies each fixed periodic itinerary separately. It gives no uniform certificate for a phase with an arbitrary future, and the minimum dimension even for ALT remains open.
