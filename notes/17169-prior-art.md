# Has anyone studied machine 17169?

20 December 2026 · [Census](small-machine-families.md) · [Search program](../experiments/SmallMachine17169Prior.py)

**I found the same output set, the same space of transition tables and
a general theory covering one evaluation of the recurrence. I found no
verified earlier treatment of the same orbit problem.** The question
remains unresolved in this project. The evidence does not establish that
the research community recognizes it as an open problem.

## What would count as a match?

The [machine](../lean/SmallMachineSlow.lean#L17-L58) starts in state 0,
reads low bits first, continues on zeros and discards the first output
bit on every tick. Let $F(0)=0$. For $n\ge0$ the arithmetic description is

$$
\begin{aligned}
F(4n)=F(4n+3)&=2F(2n),\\
F(4n+1)=F(4n+2)&=4F(n)+3.
\end{aligned}
$$

Use the base case at zero. After reading two equal bits the first retained
bit is zero and the scan is in state 1. Its remaining output on $n$ is
$F(2n)$. After unequal bits the retained bit is one and the scan is in
state 0, whose full output is $2F(n)+1$. This proves the equations.

The question is whether for **every** $x\ge0$ there exist $0\le i<j$ with
$F^i(x)=F^j(x)$. We looked for the map itself, an exact change of
coordinates preserving this question, or a general theorem implying the
answer. A sequence giving one application, a census of the same tables
and a theorem about the set of attainable values are different levels
of overlap.

## An exact match for the set of possible outputs

Let $D$ consist of nonnegative integers with no adjacent ones in binary,
the fibbinary numbers including zero. See [Lindroos, Sills and Wang,
p. 61](https://www.fq.math.ca/Papers1/52-1/LindroosSillsWang.pdf#page=1)
and [OEIS A003714](https://oeis.org/A003714).

**Short deduction from the recurrence.** Every output is divisible by
three, by induction. Put $H(x)=F(x)/3$. Its two rules append either a
zero to $H(2n)$ or the bits 01 to $H(n)$. Hence $H(x)\in D$.
Conversely $H(2z)=z$ for every $z\in D$. The base case is zero and
the two possible forms of a positive $z$ give the induction steps

$$
H(4u)=2H(2u)=2u,\qquad
H(8u+2)=4H(2u)+1=4u+1.
$$

In both cases $u\in D$. Thus the image is **exactly** $3D$. Since
$3z=z+2z$ involves no carries on $D$, every run of ones in the result
has even length. Conversely, splitting each such run into pairs recovers
the unique $z$.

- [A277335](https://oeis.org/A277335) gives precisely $3D$, including zero.
  [A290258](https://oeis.org/A290258) omits zero. The entries enumerate
  the values in increasing order. For example, the former gives 6 at
  index 2 while $F(2)=3$.
- [Rampersad and Wiebe, *Integers* 24 (2024), Theorem 16, pp. 15–16](https://math.colgate.edu/~integers/y73/y73.pdf#page=15)
  characterize the support of their binomial parity sum $T_m$ by
  divisibility of every one-run length by $m$. At $m=2$ this is exactly
  our image. Their predicate answers whether a value is possible.
  It does not specify which value comes next.
- The image is the smallest set containing zero closed under $x\mapsto2x$
  and $x\mapsto4x+3$. Both multipliers are powers of two, so
  [Kärki, Lacroix and Rigo, Definition 3 and Theorem 9](https://cs.uwaterloo.ca/journals/JIS/VOL13/Rigo/rigo6.pdf#page=6)
  also give a binary finite automaton recognizing it.

**What iteration becomes.** After one tick every orbit is in $3D$.
Under the bijection $z\mapsto3z$ from $D$ to $3D$ the exact update is

$$G(z)=H(3z),\qquad F(3z)=3G(z).$$

Every $G$-orbit repeats if and only if every $F$-orbit repeats. The
five-cycle $15,30,27,60,54$ becomes $5,10,9,20,18$. This change of
coordinates was used to search for prior work. The image alone cannot
decide the question.

## Two close matches with different dynamics

**Double every one.** [A088698](https://oeis.org/A088698) gives a map
$E$ that replaces each binary 1 with 11. It maps the nonnegative integers
bijectively onto the same $3D$. A positive input gains at least one bit
on every iteration of $E$. In contrast $F(1)=F(2)=3$ and $F(3)=0$.
This also gives another exact search target on ordinary nonnegative
integers, $E^{-1}FE$, conjugate to the restriction of $F$ to its image.

**XOR contraction.** The compressed output $S=E^{-1}F$ agrees with
[OEIS A309952](https://oeis.org/A309952) for the first eight inputs.
Both start $0,1,1,0,2,3,3,2$. The OEIS rule replaces every disjoint
bit pair by its XOR. On a pair of equal low bits it returns twice its
value at $n$, whereas $S(4n)=S(4n+3)=2S(2n)$. At input 8 the OEIS
rule gives 2 and $S$ gives 4. Also $S$ by itself only changes the output
encoding. Iterating in the new coordinates requires $S\circ E$.

## The same table in existing automata research

- [Stephen Wolfram, *Iterated Finite Automata* (2003)](https://www.stephenwolfram.com/publications/iterated-finite-automata/)
  considers all $6^6=46{,}656$ three-state, two-symbol rules. His
  `ToFARule` numbers the same six transitions as **43069**, since his
  base-six digits run from most to least significant with input 1 before
  0 in each state, giving $531221_6$. This is our translation into his
  numbering. I found no individual claim about that rule in the article.
  His `FAStep` returns one symbol for each input symbol. On a fixed
  length tape repetition is automatic by finiteness. Even on an
  unbounded zero tail, retaining all outputs here gives $2F(x)+1$.
  For instance the all-zero input emits 1 followed by zeros. Dropping
  the first emission makes zero a fixed point.
- [Zhang, *Complexity and Universality of Iterated Finite Automata*,
  Definitions 3–4 and §3.1](https://content.wolfram.com/sites/13/2019/03/18-1-7.pdf#page=3)
  specifies an $n$-cell turn. The main enumeration uses two states and
  three colors. The paper also discusses Wolfram's three-state examples.
- [Maeno, Tsujimoto and Yura, Definition 2.3](https://arxiv.org/pdf/2412.05014#page=2)
  give the label **MA-[3,2,433,54]** for the underlying table by their
  convention, since $121001_3=433$ and $110110_2=54$.
  [Definition 3.5 and §4.3](https://arxiv.org/pdf/2412.05014#page=5)
  narrow the three-state analysis to 720 bijective tables. State 1
  reading 1 and state 2 reading 0 both produce state 0 and emit 1, so
  17169 fails this prerequisite.
- [Tyapaev, §4, pp. 3–4](https://arxiv.org/pdf/1709.02644#page=3)
  explicitly models dropping initial emissions as a delay on the
  $p$-adic integers. For $p=2$ our scan has delay one. A measure-preserving
  map would give the residue class $1\bmod4$ a preimage of measure $1/4$.
  Its preimage is empty by the two-bit rule. Moreover a measure-one
  result for infinite words could miss all nonnegative integers.

## Arithmetic comparisons

The sequence of single evaluations is **2-regular**. If
$v(n)=(F(n),F(2n),F(2n+1),1)=(a,b,c,1)$, then

$$v(2n)=(b,2b,4a+3,1),\qquad v(2n+1)=(c,4a+3,2b,1).$$

These are fixed linear updates on four coordinates, as in
[Allouche and Shallit, Theorem 2.2(d–e)](https://cs.uwaterloo.ca/~shallit/Papers/as0.pdf#page=3).
This addresses the bits of the argument of $F$. Both $x\mapsto0$
and $x\mapsto2x$ are 2-regular and have opposite behavior on positive
inputs.

Two tests rule out particularly simple identifications.

1. [Caucal and Rispal, p. 1 and Proposition 4](https://arxiv.org/pdf/2205.14018#page=9)
   study $f_{a,b,d}$ with $f_{a,b,d}(dn)=n$. Such maps and their
   positive iterates are onto. Our map misses 1. A bijective change of
   coordinates on the full domain preserves surjectivity.
2. [Conway, *Unpredictable Iterations*, p. 219](https://gwern.net/doc/cs/computable/1972-conway.pdf#page=1)
   uses affine formulas on residue classes of one fixed modulus. In the
   present coordinates even an eventual formula on the multiples of
   any $d>0$ fails. Indeed $F(4n)=2F(2n)$ forces its constant term to
   vanish by taking large multiples $n$ of $d$. For a sufficiently
   large even multiple $m=2^r u$ with $u$ odd this would imply
   $F(3m)=3F(m)$. Cancel $2^{r-1}$ by the same recurrence to obtain
   $F(6u)=3F(2u)$. Both $F(6u)$ and $F(2u)$ equal 3 modulo 4, a
   contradiction. This check allows no conclusion about indirect
   simulations or other encodings.

## Search record and reproducibility

The search covered the recurrence fragments, its interleaved even and
odd subsequences, the cycle and its rotations, fibbinary and Zeckendorf
representations, even one-runs, XOR contraction, regular sequences,
iterated and delayed transducers and both alternate table numbers.
I checked the cited primary texts and OEIS records. GitHub code searches
for the alternate labels, the cycle and numerical prefixes gave no
verified implementation. They depend on indexing and punctuation.
I could verify only the preview and figure descriptions for
[Siwak, *Iterons of Automata*](https://link.springer.com/chapter/10.1007/978-1-4471-0129-1_11).

The [search program](../experiments/SmallMachine17169Prior.py) checks the
arithmetic formula against the census decoder for inputs 0 through 4095.
It compares **21 target sequences** and three positive controls with the
[official OEIS export at 44796b6](https://github.com/oeis/oeisdata/tree/44796b6a021f8a455bdb1e726f06fd8086ba366f).
Each target contributes a block starting at each of indices 0 through 4.
A block can match anywhere in an entry's concatenated %S, %T and %U term
fields, using whole terms. The script includes the two related census
codes, state scans, compressed outputs, the second iterate and the exact
maps on fibbinary and compressed coordinates.

| Block length | Entries with enough terms out of 402,998 | Results for the 21 targets |
|---:|---:|---|
| 12 | 370,741 | No matches |
| 8 | 390,441 | 18 candidate entries across three transformed sequences. None for $F$ itself or either conjugate on integer indices. |

All three controls recovered their expected OEIS entries at both lengths.
The eight-term hits include A309952 above. A shorter entry, a longer
initial offset, a formula without matching displayed terms or an
untried encoding can evade these checks. The search does not cover
supplemental b-files.

From the repository root, using Python 3 and an archive of about 201 MiB
in a scratch directory, run the following commands.

~~~sh
work=$(mktemp -d)
rev=44796b6a021f8a455bdb1e726f06fd8086ba366f
curl -fLsS "https://codeload.github.com/oeis/oeisdata/tar.gz/$rev" -o "$work/oeis.tar.gz"
tar -xOf "$work/oeis.tar.gz" '*/seq/*/*.seq' | python3 -B experiments/SmallMachine17169Prior.py
tar -xOf "$work/oeis.tar.gz" '*/seq/*/*.seq' | python3 -B experiments/SmallMachine17169Prior.py --length 8
~~~

**Decision.** No verified source located in this search settles the
orbit question. Preserve the exact image and alternative encodings for
review. [Claude was asked for independent criticism](https://github.com/smangano/numlogic/commit/00b991b).
Defer further proof work until that review. The most useful check is
whether a known theorem applies to $G$ on $D$ or to $E^{-1}FE$ on the
nonnegative integers. An existing proof for either would settle our target.
