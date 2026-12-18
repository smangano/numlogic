# How long can a low-bit comparator miss a Collatz drop?

**Research note, under review.** This is a written argument for a stronger low-alignment bound than [Theorem 11](../output/pdf/synchronous-rankings.pdf#page=12). The last section distinguishes the Lean results from the steps proved here on paper. No convergence assumption or claim of priority is needed.

Let $T$ halve even numbers and take odd $x$ to $(3x+1)/2$. Let $S$ use $(3x-1)/2$ instead. Write $\operatorname{width}(x)$ for the number of bits of a positive integer and $\lambda=\log_2 3$.

Fix a transitive well-founded strict order $\prec$ on positive integers. A fixed $q$-state deterministic automaton recognizes $y\prec x$ by scanning the binary words for $(x,y)$ together, units first, using a blank distinct from 0 and 1 after the shorter word ends. The words are canonical, so the last bit read on each track is 1. Reversing the entire paired word before recognition gives the same class of relations. The order may leave pairs incomparable.

**Claim.** For every fixed cutoff $B$ there are constants $C,K,N_0$ such that for every $N\ge N_0$ some seed $z$ of width $n$ and some integer $r$ satisfy

$$
 N\le n\le N+C,\qquad r\ge \lambda n-K\log_2 n,
$$

$$
 T^t(z)>B\quad(0\le t\le r),\qquad
 T^t(z)\not\prec z\quad(1\le t\le r).
$$

So even a comparison that may choose its own time to show progress cannot guarantee a drop within $1.5n$ ticks for all sufficiently wide seeds. This is a worst-case statement about one fixed order at a time. There is no claim about typical seeds, the same seed working for all orders, or the length of a general mathematical proof of Collatz.

## 1. Why changing the bits helps

Start with a seed $x=H2^V-c$. For $V$ steps it follows the same parity choices as the negative integer $-c$. If $S$ sends $c$ to 1 after a fixed number of steps, nearly all those ticks are odd. Once $V$ exceeds that fixed number, the result at time $V$ is $H3^{V-d}-1$, where $d$ is the number of even ticks before $c$ reaches 1. Even if every later tick halves, there is enough room above the original width for about $(\lambda-1)V$ more ticks.

The difficulty is that a reader can prefer larger integers. We will identify a fixed binary pattern which **no preferred answer can display above the seed**. We then vary $H$ over many choices with the same effect on the reader. At each time the choices missing the pattern are sparse. A count over all times leaves a single seed that works throughout.

## 2. A pattern forbidden above the seed

For a word $w$, let $\mu(w)$ be the relation on the reader's states consisting of all pairs $(s,t)$ such that, starting at $s$, the first track $w$ paired with **some** binary word of the same length reaches $t$. No blanks are used here. Concatenation composes relations. The image $M$ is a finite monoid, with identity the empty word's relation. We call $\mu(w)$ the type of $w$.

**A word that can enclose arbitrary bits.** Concatenate one representative of every type and append a final 1 to obtain $u$. Given any word $v$, replace the representative of its type in $u$ by $v$. The bits before and after that slot give words $a,b$ with

$$
  \mu(avb)=\mu(u),\qquad |a|+|b|\le |u|.
$$

The words $a,b$ depend only on the type of $v$, and $b$ ends in 1. This is the only finite monoid fact we need.

Fix $W\ge1$. Take a $\prec$-minimal positive integer among those containing $u1^j u$ for **some** $j\ge W$. Such words exist since $u$ ends in 1. No lower answer can contain

$$
 P=u1^q u
$$

entirely beyond the end of this seed. Otherwise the $q$ ones read against blanks visit $q+1$ states counting the two endpoints. Repeating a loop there increases the middle run to at least $W$, with both copies of $u$ intact. The longer word is still canonical and accepted, contradicting minimality.

The same exclusion holds for **every canonical replacement of the seed of the same type**. Indeed, given an accepted answer for the replacement, keep its entire suffix facing blanks. The definition of type supplies paired bits against the original seed reaching the same state before those blanks. The retained suffix contains $P$, so the resulting answer is canonical and contradicts the exclusion for the original seed. The new seed need not be minimal.

Write the original seed as $(A u)1^j(u D)$ in reading order. The final $D$ is empty or ends in 1. We can shorten the run to $j'=W+O(1)$, keeping its type, by replacing $1^{j-W}$ by a shortest unary word of the same type. We may also replace each parenthesized word independently by any word of the same type.

**Many representatives.** For each $L$ choose a most frequent type among all $2^L$ words $v$ of length $L$. At least $2^L/|M|$ of them give distinct words $avb$ of one common length $L+O(1)$ and type $\mu(u)$. For $A$ prepend a bounded representative of its type. For $D$ append the empty word if $D$ is empty. Otherwise write $D=D'1$, shorten $D'$ within its type and append the final 1 again. This keeps the result canonical and gives the same count for both parenthesized types. All bounds are uniform because there are only finitely many types. In particular, for the high word we have at least $\eta 2^\ell$ canonical choices of a single length $\ell=L+O(1)$ with $\ell\ge L$, for a fixed $\eta>0$.

## 3. Choosing the low word once per type

We need the following result for $S$.

> Every regular set of canonical binary positive integers of positive upper natural density contains a number whose $S$-orbit reaches 1.

This is the minus-sign case of Corollary 21 in [fourier_wren, rStation 64, v3, §10.4](https://rstation.ai/problems/collatz/papers/64). That online manuscript proves a stronger automaton criterion in Theorem 20. Section 6 gives a self-contained argument. [Lean verifies the density lemma](../mathlib/SmallMachineRankBasin.lean) and [its application to the required low words](../mathlib/SmallMachineRankBasinGuard.lean).

For a required low type, consider the set of integers $c$ obtained from nonzero words $d$ of that type by
$$
 a=|d|,\qquad c=2^a-\operatorname{val}(d),
$$
where the value reads the first bit as the units bit and the word may have high zeros. This set is regular. On the canonical digits of $c$, complement and add one with a single carry to compute $-c$ modulo successive powers of two. Track the type of the output. At the end accept if some number of additional zero input bits, possibly none, finishes in the required type. This is a finite reachability test on states. Since $0<c<2^a$, the output is nonzero.

For each of the lengths $a$ supplied by Section 2, distinct words of length $a$ give distinct integers below $2^a$. Thus the set has positive upper density. Choose one such $d$ with $S^h(c)=1$ for each required type. There are only finitely many choices to make. Consequently $a,c,h$ and the number $d_0$ of even ticks before time $h$ are bounded independently of $W,L$. No feasible numerical bound on those constants is implied.

With this low word and one of the high words of value $H-1$, our new seed is

$$
 x=H2^V-c,\qquad V=a+j'=W+O(1),\qquad m=\operatorname{width}(x)=V+\ell.
$$

Indeed the middle ones add $2^V-2^a$ to the low value $2^a-c$. We have $2^{\ell-1}<H\le2^\ell$ and at least $\eta 2^\ell$ choices of $H$. Each seed has the exclusion from Section 2.

## 4. Counting choices of the high bits

Write $y_t=T^t(x)$. With $s_t$ the odd count of $c$ under $S$ through $t$ steps, the elementary lifting identity is
$$
 y_t=H3^{s_t}2^{V-t}-S^t(c)\qquad(0\le t\le V).
$$
Before each of those steps the first term is even, so the parity is forced by the second. Thus, for $h\le t\le V$, we have $y_t=HA-1$ with $A=3^{t-d_0}2^{V-t}$.

After the lift, write $t=V+k$ and let $p$ count the odd inputs in those $k$ new ticks. Then

$$
 2^k y_{V+k}=H3^{V-d_0+p}-3^p+E,\qquad
 0\le E\le 3^k-2^k.
$$

Indeed $E$ starts at 0. At step $i$ it stays fixed on an even tick and becomes $3E+2^i$ on an odd tick. Consequently, for $A=3^{V-d_0+p}/2^k$,

$$
 |y_{V+k}-HA|\le (3/2)^k.
$$

The bound is uniform over all continuations. For now fix a time and, after $V$, a possible value of $p$. We count the choices with **that** count that miss the pattern. Define

$$
 f=\lfloor\log_2 A\rfloor+\ell+2,\qquad
 b=\min(\ell,f-m),\qquad g=f-b.
$$

We only use these when $b\ge 5$. The $b$ digits at positions $g$ through $f-1$ are entirely above the seed since $g\ge m$. These are positions in the answer, with the units digit numbered 0. The scale $f$ is fixed for the whole count, even if different answers have different widths.

Take $R=\lfloor\lambda V\rfloor-2L$, with $L$ logarithmic in $W$ as specified below. Up to time $V$ the error is 1. For $V<t\le R$ we have $k<V$ and $(3/2)^k<2^V\le 2^g$. In both cases $|y_t-HA|\le 2^g$. Also

$$
 2^{f-3}<HA<2^{f-1}.
$$

So $y_t<2^f$, and we can read $\lfloor y_t/2^g\rfloor$ as a $b$-bit word, filling in zeros at the high end. A copy of $P$ in this word is genuine, because its final bit in reading order is 1. Artificial high zeros cannot complete it.

For each specified $b$-bit value, $HA$ must lie in an interval of length at most $3\cdot 2^g$ after allowing for error on both sides. The number of possible integers $H$ is at most
$$
 1+3\cdot 2^g/A\le 13\cdot 2^{\ell-b}.
$$
This bound counts all integers in the interval. No distribution hypothesis on the allowed $H$ or their parity histories is involved.

Let $s=|P|$. Among all $2^b$ words, those missing $P$ are at most
$$
 2^b(1-2^{-s})^{\lfloor b/s\rfloor},
$$
by testing disjoint slots of length $s$. Therefore the fraction of our at least $\eta 2^\ell$ choices that fail at this time with this count is at most $C_1\rho^b$, where $0<\rho=(1-2^{-s})^{1/s}<1$ and $C_1$ is fixed.

### One choice works at all times

For $h\le t\le V$,
$$
 f-m=\lfloor(\lambda-1)t-\lambda d_0\rfloor+2.
$$
For a sufficiently large **constant** $t_0$ this is at least $\delta t$ for $t\ge t_0$, where $\delta=(\lambda-1)/2$. Choose $t_0$ above all the finitely many $h$ and large enough that $\delta t_0\ge5$. The fraction failing at some time from $t_0$ to $V$ is at most
$$
 C_1\sum_{t\ge t_0}\rho^{\delta t} + C_1(V+1)\rho^\ell.
$$
The first term can be made less than $1/4$ by increasing $t_0$ once.

For $V<t\le R$, even setting $p=0$ gives
$$
 f-m\ge (\lambda-1)V-k-\lambda d_0+1
       \ge 2L-\lambda d_0+1\ge\ell
$$
for large $L$. Hence $b=\ell$. There are only $O(V^2)$ pairs $(k,p)$ with $0\le p\le k\le R-V$. The total extra fraction lost is $O(V^2\rho^\ell)$.

Take $L=\lceil C_2\log_2 N\rceil$ with $C_2>3/\log_2(1/\rho)$ and $W=N-L+t_0$. Then $V\sim N$ and $\ell\ge L$. The two terms involving $\rho^\ell$ tend to zero. For every sufficiently large $N$ at least one $H$ survives the entire count. For that one seed all the $y_t$ from $t_0$ through $R$ display $P$ above $x$, so none ranks below $x$.

## 5. Removing the initial wait

Let $i$ be the last index in $1,\ldots,t_0-1$ with $y_i\prec x$, or 0 if there is none. Set $z=y_i$ and $r=R-i$. If a later term through $R$ ranked below $z$, transitivity (or $i=0$) would put it below $x$, contradicting either the choice of $i$ or the exclusion. Each tick changes width by at most one. All terms before $t_0$ have width at least $m-t_0$ and all terms from $t_0$ through $R$ exceed $2^m$ or equal it. These lower bounds suffice for any fixed cutoff once $N$ is large.

We have $N+t_0\le m=W+L+O(1)=N+t_0+O(1)$, so $n=\operatorname{width}(z)$ lies in $[N,N+O(1)]$. Finally
$$
 r=\lfloor\lambda V\rfloor-2L-i
   \ge\lambda n-(\lambda+2)L-O(1).
$$
This proves the claimed bound. The factor $\log_2 3$ comes from the height of the orbit at the end of the lift, followed by the most pessimistic possible sequence of halvings. The proof gives no upper bound on the true worst wait.

## 6. A direct proof of the density step for $S$

Here is an alternative route to the special case of Corollary 21 used above. The idea is to start with several different low words. Extend **all** of them by identical higher bits until they produce the same value and odd count. Then choose the remaining bits to reach 1, while ensuring that at least one low word leads the automaton to accept.

### 6.1 One common extension

Extend $S$ by $S(0)=0$ for prefixes only. After fixing $a$ low bits of value $c_i$, an arbitrary high part $b$ gives

$$
 S^a(c_i+2^a b)=M_i+3^{s_i} b,\qquad M_i=S^a(c_i),
$$

where $s_i$ is the number of odd ticks. The same formula persists as we append common bits and advance one tick per bit. In particular the next bit can force either parity of any one selected expression, since its slope is odd. We show how to merge any two expressions. Already merged expressions stay identical.

**Different counts.** Call the two constant terms $M,N$ and their counts $s<t$. Put $F=N-1-3^{t-s}(M-1)$. Appending the next bit adds matching multiples of the slopes and leaves this expression unchanged before the tick. If $F=0$, both inputs have the same parity. Force both even once, changing $F$ to $(3^{t-s}-1)/2\ne0$. Now force the smaller-count input odd. While $F$ is even, both inputs are odd and the new $F$ equals $3F/2$. This can continue only finitely many times since a nonzero integer has finite 2-adic valuation. When $F$ is odd the larger-count input is even, reducing $t-s$ by one. Repeat until the counts agree.

**Equal counts.** Order the constant terms so that $N=M+\Delta$. If the gap is zero we are done. For an even positive gap force both even and halve it. For an odd gap put $p=v_2(3\Delta+1)\ge1$. Choose the next $p+1$ bits, of value $b$, so that
$$
 3(M+3^s b)-1\equiv0\pmod{2^{p+1}}.
$$
The coefficient of $b$ is odd, hence invertible. The smaller input is odd only at tick 0 of this block. Three times the larger input is congruent to $2^p$ modulo $2^{p+1}$, so the larger is odd only at tick $p$. Both counts rise by one, and the new gap is
$$
 \frac{3\Delta+1-2^p}{2^{p+1}}\in[0,\Delta).
$$
This proves termination by descent on the gap. Merging one more expression at a time handles any finite list. For example, $26$ and $27$ give respectively
$$
 26\to13\to19\to28\to14\to7,\qquad
 27\to40\to20\to10\to5\to7.
$$
Both have two odd inputs, so adding $32b$ to both starts changes both endpoints to $7+9b$.

Balanced coalescence also appears in [fourier_wren, Lemma 17](https://rstation.ai/problems/collatz/papers/64) and, quantitatively for the plus map, in [Petojević and Tamura, §13](https://arxiv.org/html/2611.39424v1#S13). For the latter see the [project's separate synchronization audit](../paper/synchronization-audit/README.md). This proof requires only existence.

### 6.2 Fixing the high digits and length

Suppose the common extensions have reached length $K$ and common expression $M+3^s b$. We can send all these inputs to 1 while prescribing any finite string of leading digits starting with 1 in ordinary high-first notation, and any total length modulo a given $D\ge1$.

If $s>0$, $M$ is prime to 3 since the last odd step gives a unit and later halvings preserve this. Choose $k\ge0$ with $2^k\equiv M\bmod 3^s$. This is possible because 2 generates the units modulo $3^s$. Indeed $v_3(4^{3^i}-1)=i+1$ by successive cubing, so the order of 2 is $2\cdot3^{s-1}$. If $s=0$, take $k=0$.

Choose a positive multiple $j$ of $D$, then a sufficiently large multiple $A$ of $2D\cdot3^{j+s}$. Set
$$
 U=1+2^j(2^A-1)/3^j,\qquad b=(2^k U-M)/3^s.
$$
The first number is an integer congruent to 1 modulo $3^s$ by the same order calculation. Thus $b$ is a positive integer for large $A$. Each of the first $j$ steps on $U$ uses $S(1+2v)=1+3v$, giving $S^j(U)=2^A$. The common endpoint $2^k U$ therefore reaches 1.

For fixed $j$ as $A$ tends to infinity, every completed input $x_i$ satisfies
$$
 \log_2 x_i=K+k+j+A-(s+j)\lambda+o(1).
$$
The finitely many low prefixes contribute only to the vanishing error. For a leading word of length $f$ and value $F$, and length residue $l$ modulo $D$, aim strictly inside the interval
$$
 (l-1)+\big(\log_2(F/2^{f-1}),\log_2((F+1)/2^{f-1})\big)\pmod D.
$$
It has nonzero length. Since $\lambda$ is irrational, varying $j$ over multiples of $D$ makes the main term dense modulo $D$ independently of $A$, which is zero modulo $D$. First choose $j$ to hit the interior. Then take $A$ large enough that all errors fit. The high digits come entirely from the common extension.

### 6.3 Ensuring acceptance

Use a complete deterministic automaton for the regular language, reading from the units end and accepting only canonical words. There is a reachable closed strongly connected component $Q$ containing an accepting state. Otherwise a uniformly random word would have exponentially small acceptance probability in its length. Indeed, from every state a bounded-length path enters some closed component. Independent blocks of that bounded length have a uniform positive conditional probability of entering one if none has been reached yet. Summing the resulting exponentially small fractions over binary lengths gives zero upper natural density.

Let $D$ be the period of $Q$, the gcd of its closed walk lengths. Partition $Q$ into cyclic classes $Q_i$ modulo $D$, so every letter advances the class by one. For completeness, fix a vertex and label each vertex by the length of a path from it modulo $D$. Appending a common return path shows that the label is well defined. The closed walks at the fixed vertex have the same gcd, by going to any other vertex and back with or without one of its loops. Finitely many of these lengths already have gcd $D$. Their nonnegative sums contain every sufficiently large multiple of $D$ because after dividing by $D$ the sums realize every residue modulo the first length, and that length can then be added repeatedly.

Consequently, after a fixed path into $Q$, we can choose a common length $a$ and one low prefix of that length reaching each state of one whole class $Q_i$. Apply Section 6.1 to those prefixes.

Choose a word $w$ minimizing the size of the image $I=Qw$. For any word $v$, $Qvw\subseteq I$ and equality follows by minimality. Because all letters advance the cyclic classes, this gives the more precise identity
$$
 Q_i v w= I\cap Q_{i+|v|+|w|}.
$$
Every preimage in $Q$ of a member of the right side must belong to $Q_i$.

Pick $r\in I$ and a nonempty word $z$ sending $r$ to acceptance within $Q$. Such a path exists even if $r$ itself accepts, by using a positive return loop. The word $z$ must end in 1 since only canonical words are accepted. Use Section 6.2 to prescribe the final symbols $wz$ in reading order and the total length $n$ so that $i+n-a-|z|$ is the class of $r$ modulo $D$. The common continuation after the first $a$ bits has form $vwz$. By the identity, at least one of the chosen prefixes reaches $r$ just before $z$. This input is accepted and reaches 1, proving the density step.

### 6.4 What Lean proves

[`Basin.regular_meets_one`](../mathlib/SmallMachineRankBasin.lean) proves the density statement of Section 3 with an arbitrary lower bound on the witness. The input predicate $P$ can be any predicate on natural numbers recognized by a finite deterministic reader on the units-first binary digits of **positive** inputs. No behavior is required on noncanonical words. Positive upper natural density means there is a fixed integer $e>0$ such that for every $N$ some $X\ge N$ satisfies

$$
 X\le e\cdot\#\{x:0<x<X,\ P(x)\}.
$$

For every $N$ the conclusion supplies $c>N$ and $t$ with $P(c)$ and $S^t(c)=1$. The Lean proof does not assume the statement of the online manuscript. Its main steps are as follows.

1. [Counting exact lengths](../mathlib/SmallMachineRankDensity.lean) gives a fixed positive fraction of all binary words at arbitrarily large lengths. The reader also remembers the last bit so it accepts only canonical strings.
2. [`dense_prefix`](../mathlib/SmallMachineRankDense.lean) finds a low prefix length $a$, a period $D>0$ and a fixed high word $z$. For every middle of length divisible by $D$, some $a$-bit low prefix makes the whole word acceptable. Instead of using the graph period from Section 6.3, Lean repeats a set of states reachable in exactly the same number of steps, then minimizes the size of its image.
3. [`common`](../mathlib/SmallMachineRankMerge.lean) merges all $2^a$ low prefixes using the same further bits. In the unequal-count case it forces the larger-count input even, halving the absolute difference of the two appropriately scaled inputs until their parity differs. This is a variant of Section 6.1.
4. [`power_unit` and `period_large`](../mathlib/SmallMachineRankRoot.lean) supply the required powers of two modulo powers of three. [`lead`](../mathlib/SmallMachineRankLead.lean) gets the high digits and length class using integer inequalities. It takes a ratio of powers close to 1 and bounds its first crossing of the target interval. This replaces the irrational rotation in Section 6.2.

The intermediate theorem [`accepted_block`](../mathlib/SmallMachineRankBasin.lean) gives a stronger description. For arbitrarily large $a$ there is an $H>0$ such that the block

$$
 [H2^a,(H+1)2^a)
$$

contains an accepted integer and **every integer in the block is at 1 at one common time under $S$**. The proof enlarges the low prefix length in multiples of the period before merging. The automaton can choose an acceptable low prefix after the high digits are fixed. This does not assert that every member of the block is accepted.

**Application to the reader.** [`offset_regular`](../mathlib/SmallMachineRankOffset.lean) builds the finite reader for the offsets in Section 3. If the two surrounding pieces together cost at most $C$ bits, [`offset_count`](../mathlib/SmallMachineRankWrapDensity.lean) gets at least $2^j/(C+1)$ distinct offsets below $2^{C+j}$ for every $j$. The offset and the length of the left piece recover the $j$ middle bits. [`guarded_family`](../mathlib/SmallMachineRankBasinGuard.lean) then gives one bound for the offset, its hitting time and $V-W$ before $W$ is chosen. The high word is still free to vary within its type.

## 7. Two actual ranking examples

Use the [two-state reader for ordinary numerical order](../lean/SmallMachineRankNumeric.lean). Start in state 0. At equal digits keep the current state. At unequal digits replace it by the digit on the seed track, treating a blank as 0. Accept state 1. The last unequal column is the most significant difference, so acceptance means $y<x$.

Take $u=01$ in **reading order**. For any middle $v$, the word $0v1$ has the same type as $u$. To reach either final state from any initial state, reply with a 1 to the first 0, copy the middle, then reply with 1 or 0 to the final 1. The guard has both required properties without needing the longer general construction. The actual marker is

$$
 u1^2u=011101\quad\text{in reading order, or}\quad101110\quad\text{in ordinary binary notation}.
$$

The unique shortest qualifying seed is $u1^Wu$, so it is the numerical minimum. Keep $d=u$ and $j'=W$. Thus $c=4-2=2$, $S(2)=1$, $d_0=1$ and $V=W+2$. For the high part take $0v1$ with $v$ any mixed $L$-bit word, meaning it contains both digits. Mixed words all have full type, since replies of all zeros and all ones reach opposite states. There are $2^L-2$ choices. The allowed multipliers are precisely

$$
 H=2^{L+1}+2i+1,\qquad 1\le i\le 2^L-2.
$$

Choose $i=1$. Then $x=H2^V-2$. Only ticks 1 and 2 fall below $x$ through the tested horizon. The shifted seed from Section 5 is

$$
 z=T^2(x)=3H\,2^{V-2}-1.
$$

| Quantity | Smaller example | Larger example |
| --- | ---: | ---: |
| $V$ | 4,096 | 131,072 |
| $L$ | 768 | 17,408 |
| $H$ | $2^{769}+3$ | $2^{17409}+3$ |
| First protected tick $t_0$ | 766 | 17,406 |
| Last tested tick $R$ | 4,956 | 172,928 |
| Required windows displaying the marker | 4,191 of 4,191 | 155,523 of 155,523 |
| Of these, ticks strictly after $V$ | 860 | 41,856 |
| Width of $z$ | 4,865 | 148,481 |
| Ticks with no drop below $z$ | 4,954 | 172,926 |

The [integer replay](../paper/check-guarded-reader.py) checks the marker inside the **specific $b$-bit window of Section 4** at every tick from $t_0$ to $R$, even after the initial parity block ends. The last miss is at tick 695 in both cases. A second check uses the actual comparator on each iterate. [Lean independently verifies](../lean/SmallMachineRankNumericWait.lean) both widths, the cutoff $2^{256}-1$ and the absence of a drop below $z$ over the stated intervals, by the initial growth and maximum subsequent width loss. The marker locations themselves are checked by Python. Ordinary order allows this shorter proof of the wait. The marker test checks the more demanding construction used for arbitrary readers.

### A finite count before choosing the high word

The larger example also makes the Section 4 count nonvacuous. Here $N=2^{17}$, $L=1024\log_2 N$, $\ell=L+2$, and the fixed choice $t_0=17406$ gives $W=N-L+t_0$. The coincidence $t_0=L-2$ in these examples is only for the two displayed sizes. The proof for growing $N$ keeps $t_0$ constant.

Put $p=63/64$. At early ticks $b\ge\min(\ell,\lfloor t/2\rfloor)$ by $3^2>2^3$, giving at least 1,450 disjoint six-bit slots. At late ticks $b=\ell$, giving 2,901 slots. The $41,856$ late times have $876,025,152$ possible pairs of time and odd count in total. The fraction of allowed high words discarded is at most

$$
 \frac{13\cdot 2^\ell}{2^L-2}
 \left((V-t_0+1)p^{1450}+876025152\,p^{2901}\right)<\frac1{1000}.
$$

The script checks the inequality using exact fractions. Thus the count certifies a large set of choices, and the orbit replay supplies a specific one. The smaller example illustrates the marker test alone without relying on this estimate.

## 8. Verification and limits

Run the following from the repository root with Lean 4.29.0 and a [built Mathlib v4.29.0 checkout](five-state-progress.md#reproduce).

```sh
python3 -B experiments/SmallMachineRankAudit.py --mathlib /path/to/mathlib4
python3 -B paper/check-guarded-reader.py
python3 -B paper/check-low-linear.py
```

The last script retains the earlier arithmetic controls with unrestricted high words, including the 105-bit example with pattern 111. Those tests are separate from the two ranking examples above.


| Step | What is checked |
| --- | --- |
| Flexible end words | [`Low.Guard.guarded_flanks`](../lean/SmallMachineRankGuard.lean) proves the existence of one fixed guard, bounded extra bits on arbitrary words on both sides, and exclusion for every compatible canonical seed. |
| Arithmetic after time $V$ | [`Low.tail_after_one` and `Low.tail_bins`](../lean/SmallMachineRankTail.lean) give the exact identity, the sharper $E+2^k\le3^p2^{k-p}$, and a bound of one bin after discarding enough low bits. |
| Initial shift | [`Low.Guard.window`](../lean/SmallMachineRankGuard.lean) converts the marker interval to a shifted failure, including the cutoff and width bounds. |
| A related extension rule | [`Low.repeat_table`](../lean/SmallMachineRankRepeat.lean) preserves every comparison within a lifted orbit segment under a common insertion of ones of length divisible by $\operatorname{lcm}(1,\ldots,q)$, under explicit size hypotheses. This result is independent of the count here. |

**What remains on paper.** The regular-language density lemma and its application to the low word are verified. For the longer horizon $(\log_2 3)n-O(\log n)$, the general high-word count, the asymptotic choice of scales and their combination remain on paper. For the shorter horizon of exactly $n$ ticks, [Lean now verifies the whole assembly](../mathlib/SmallMachineRankEntropy.lean), including an [optimal exponential count of failures](ranking-entropy.md). The two results address different horizons.

The proof can require an enormous pattern $P$, and the wait may become visible only at enormous widths. It neither gives a useful small value of $N_0$ nor shows that any one orbit avoids a drop forever. It does isolate a restriction of the proof method. A reader forced to compare two words in lockstep cannot guarantee an early drop by choosing a more ingenious ordering, even when it is free to choose the comparison time separately for each seed.
