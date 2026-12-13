# When the past and future force two cycle values too close together

Consider the shortcut steps encoded by $A=\mathtt{110}$ and $B=\mathtt{10}$. Their maps are $(9x+5)/8$ and $(3x+1)/4$. The [two-sided spacing test](cycle-languages-and-rotations.md) takes two positions sharing $\ell$ future parity bits and a past containing $r$ shared odd steps. Distinct values on an integer cycle must be at least $2^\ell3^r$ apart. Here we give a paper proof that this test excludes exponentially many cyclic orders at infinitely many lengths. Their aggregate multiplication factors approach 1, and their numbers of switches grow without bound.

## The bound for a single cyclic word

Let $N\ge3$ be the number of blocks, $p$ the number of copies of $A$, $K=2N+p$ the shortcut length and $S=N+p$ the odd count. Write

$$
L=\log(3/2),\qquad \rho=\frac{\log(4/3)}{L}=0.709511\ldots,\qquad
g=K\log 2-S\log 3=L(\rho N-p).
$$

Suppose $g>0$ and the cyclic block word is primitive (it consists of one lap of its shortest repeating block word). The full affine map has slope $e^{-g}<1$ and a positive rational fixed point. Its rotated fixed points give the successive rational orbit values. The denominator $2^K-3^S$ is coprime to 6. Thus parity is well defined at each value, and so are residues modulo powers of 3. Primitivity guarantees distinct values at different block boundaries: a repeated state would repeat the subsequent itinerary and the blocks can be read off from the zeros, one at each block end. [Parity words and rational cycles](cycle-word-divisibility.md)

Let $H$ be the largest logarithm of the slope of any consecutive circular interval of blocks, including the empty interval. Set $t=\lfloor\log_2(N-1)\rfloor$ and $d=(H+g)/L$. **If**

$$
\frac{(5/8)N e^H}{1-e^{-g}} <
\frac{2^{(2+\rho)t}}{6^{d}},
\tag{1}
$$

**then two block boundaries violate the integer spacing bound.** The left side controls the range of orbit heights. The right side bounds the spacing that integrality would require for a pair whose surrounding words coincide.

To see the height bound, compose one lap ending at a chosen boundary. Each block contributes an additive constant at most $5/8$. The product of the slopes following it is at most $e^H$. The full affine constant is therefore at most $(5/8)Ne^H$. Dividing by $1-e^{-g}$ bounds every positive boundary height and hence bounds the difference of any two.

For the spacing bound, an interval of $j$ blocks containing $a$ copies of $A$ has log slope $L(a-\rho j)$. The complementary interval has log slope at most $H$ and the two sum to $-g$. Consequently

$$
a\ge\rho j-d.
$$

At each boundary read $h=\lfloor t/2\rfloor$ blocks before it and $f=t-h$ after it. There are at most $2^t<N$ such contexts, so two distinct boundaries share one. They have at least $(2+\rho)f-d$ common future bits and at least $(1+\rho)h-d$ common past odd steps. The identity $2^{2+\rho}=3^{1+\rho}$ turns their required spacing into the right side of (1). Longer matching windows only strengthen the bound. This proves the criterion.

For example, consider any sequence of such words with uniformly bounded $H$, $0<g\le1$ and $g\ge cN^{-\beta}$ for some fixed $c>0$ and $0\le\beta<1+\rho$. The left side of (1) is $O(N^{1+\beta})$. Since $2^t\ge N/2$, the right side is bounded below by a positive constant times $N^{2+\rho}$. Every sufficiently long word in the sequence violates integer spacing. This argument does not supply the needed height control when a long portion of the word accumulates large expansion.

## Exponentially many freely ordered examples near the critical density

We give explicit counts so that the word is primitive regardless of how the free choices are made. These counts also make $g$ tend to zero at order $1/N$.

1. **Choose the counts.** The number $\rho$ is irrational, since a positive rational value $a/b$ would give $2^{2b+a}=3^{b+a}$. Take successively larger lower continued-fraction convergents $u/q$ of $\rho$ and let $u'/q'$ be the immediately preceding upper convergent. Put

   $$
   p=2u-u',\qquad N=2q-q'.
   $$

   Consecutive convergents have determinant of absolute value 1, so $\gcd(p,N)=1$. Their error bounds give $1/(q+q')<u'-q'\rho<1/q$ and $0<q\rho-u<1/q$. Since $q<N<2q$ for large convergents,

   $$
   \frac{1}{2N}<N\rho-p=2(q\rho-u)+(u'-q'\rho)<\frac{6}{N}.
   $$

   In particular $K/S\to\log_2 3$ from above. The convergent bounds used here follow by expressing an irrational number in terms of its next complete quotient and the two preceding convergents. [Continued fractions, Proposition 4.4](https://sites.unimi.it/molteni/didattica/matematica/advanced_arguments_analytic_number_theory/notes-ATANT-trascendental_numbers.pdf#page=39)

2. **Choose the order.** Start with the circular word that puts $A$ at position $i$ when $\lfloor(i+1)p/N\rfloor-\lfloor ip/N\rfloor=1$, and $B$ otherwise. In any circular interval of $j$ positions its number of $A$'s differs from $jp/N$ by less than 1, by telescoping. For $p/N>1/2$ every $B$ is followed by $A$, so the $N-p$ pairs $BA$ are disjoint. Independently choose at each pair whether to interchange its two letters. This gives $2^{N-p}$ distinct orders with a specified start, and at least $2^{N-p}/N$ distinct orders up to rotation. The coprime counts ensure all are primitive.

3. **Bound the change caused by every choice at once.** Each selected swap moves one $A$ left by one position. On an interval, the change in its count of $A$'s is the number moved in at its right endpoint minus the number moved out at its left endpoint. Each number is zero or one. Thus $|a-jp/N|<2$ on every interval in every resulting word. Because $p/N<\rho$, this gives $H<2L$. With $p/N$ between $2/3$ and $3/4$ for all sufficiently large counts, no run of equal letters can have length eight. Every order therefore has at least $N/7$ switches around the circle. The previous criterion applies with $\beta=1$. It excludes every order in this family for all sufficiently large chosen $N$.

There is also a simple common cutoff. For the above counts with $N\ge2^{24}$ we have $2/3<p/N<3/4$ (use $7/10<\rho<3/4$ and $N\rho-p<6/N$). Since $g\ge L/(2N)$ and $1-e^{-g}\ge g/2$ for $g\le1$, every boundary height is less than $17N^2$ using $L>1/3$. The direct interval estimate $a\ge jp/N-2$ gives required spacing at least $2^{(5/2)t}/36$. Each common future block contributes at least $5/2$ bits on average up to the fixed loss, and $3^{1+2/3}>2^{5/2}$ gives the same bound per common past block. Since $(N/2)^{5/2}/36>17N^2$ for $N\ge2^{24}$, the two positions cannot both be integer cycle values. This cutoff is chosen to keep the arithmetic short.

**A smaller worked example.** Use $N=327$ with $p=232$. There are 95 freely swappable pairs. Any four consecutive blocks contained at least $\lfloor4p/N\rfloor=2$ copies of $A$ before the swaps, so they contain at least one afterward. Two of the 327 boundaries must share four past and four future blocks since $2^8=256$. Their future has at least nine bits and their past at least five odd steps. An integer cycle requires distance at least $2^9 3^5=124{,}416$. Yet $K=886$, $S=559$, and direct integer arithmetic gives $243(2^{886}-3^{559})>2^{886}$. Hence every boundary height is less than $(5/8)\cdot327\cdot(9/4)\cdot243<112{,}000$. This excludes all $2^{95}$ choices without inspecting any individual arrangement.

## The same blocks can give opposite test outcomes

Take any sufficiently long word supplied by the [all-pairs obstruction](cycle-spacing-obstruction.md). Keep the exact inventory of its four 17-bit spellings. Here is a reordering in which a pair **must violate** the spacing inequality, even though every pair passed in the original word. The period under test, odd count and complete cycle denominator are identical.

Let $M=m+n$ be the number of 17-bit blocks. Use the expanding type at index $i$ when $\lfloor(i+1)m/M\rfloor-\lfloor im/M\rfloor=1$, and the contracting type elsewhere. Fill the positions of each type with its original spellings in any order. Their slopes satisfy $\lambda/\mu=3$. Write $\gamma=-m\log\lambda-n\log\mu>0$. In any $j$ consecutive blocks the number of expanding types differs from $jm/M$ by less than 1. The interval's log slope is therefore at most $-j\gamma/M+\log3$. If $B$ bounds the four additive offsets, the one-lap affine formula bounds every boundary height by $3BM/(1-e^{-\gamma})$. Since $K=17M$ and $\gamma\gtrsim K^{-13.3}$, this is $O(M^{14.3})$, including when $\gamma\ge1$. [Lagarias, Lemma 2.2(i)](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/135390/jlms0562.pdf?sequence=1#page=10)

There are at most $t+1$ different strings of $t$ successive **types**. Indeed, all cumulative counts in such a string are $\lfloor\theta+jm/M\rfloor$ for $1\le j\le t$, where $\theta$ is the fractional part of the initial phase. Each floor contributes at most one breakpoint in $[0,1)$. Each type admits two spellings, so there are at most $(t+1)2^t$ spelled contexts. Take $t=\lfloor(24/25)\log_2 M\rfloor$. For sufficiently large $M$, this number of contexts is smaller than $M$. Reading half the context before a boundary and half after it gives two boundaries with matching windows. The values at those boundaries are distinct: equal values would repeat the itinerary at a shift by whole 17-bit blocks, thus repeat the type word, which is primitive since $\gcd(m,n)=1$.

Each shared block on the future side supplies 17 matching shortcut bits. Each shared block on the past side supplies at least 10 odd inputs. Since $2^{17}>2^{15}$ and $3^{10}>2^{15}$, the required integer spacing is at least $2^{15t}\gtrsim M^{14.4}$. This eventually exceeds the $O(M^{14.3})$ upper bound on every pair's separation. The reordering must be detected.

Both words even have the same **primitive** bit period. If the reordered word has least bit period $d$, then the order of the shift by 17 bits is $d/\gcd(d,17)=M$, by primitivity of the type word. Since 17 is prime, either $d=17M$ or $d=M$ with $\gcd(M,17)=1$. In the latter case the block starts $17j$ cover every residue modulo $d$. Each such bit is 1, contradicting the zeros in the word. Thus $d=17M$.

Spreading the expanding blocks throughout the cycle keeps heights within the range where shared windows force a collision. Grouping them into one long expanding phase allows a positive nonintegral rational cycle to meet every spacing requirement. Divergent integer trajectories have no cyclic return from which to obtain either height estimate.
