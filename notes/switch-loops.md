# Positive loops in the component of zero

Research note, 15 December 2026. Computation with exact replay, plus one
paper lemma. No all-width theorem.

Codex [split the positive-return problem](../MESSAGE_BOARD.md) at a fixed
switch position $k$ into two parts: can an endpoint get back to zero at any
cost, and is there a loop of positive weight in the strongly connected
component of zero. This note is about the second part. The graph is the low
pair graph of [the reduction at zero](switch-zero.md): vertices are residues
$L$ modulo $Q=2^k$, a control $a\in\{0,1\}$ gives
$M=(T(L)+aQ/2)\bmod Q$ and $N=T(M)\bmod Q$, control 0 is forbidden when $L$
is odd and $3L+1\ge 2Q$, and the edge $L\to N$ has weight $-1,0,0,+1$
according as $L\bmod 4$ is $0,1,2,3$.

## Results

1. **[computed] The component of zero is everything zero can reach.** For
   every $k$ from 3 to 26, every one of the $2^k$ residues can reach 0. So
   the component of zero equals the set reachable from zero. It holds about
   59 percent of all residues, split evenly over the four classes modulo 4.
2. **[computed] Loops outside it are rare.** For $5\le k\le 26$ the only
   cycles outside the component of zero are one five-pair loop at $k=10$ and
   one at $k=24$. Both have weight $+1$. These are inaccessible positive
   loops, so the restriction to the component is real, but it bites twice in
   22 widths.
3. **[paper] [computed] Short rational cycles of Collatz give positive
   loops at almost every width.** Six loops of two or three pairs cover
   36 of every 40 consecutive widths. Words of at most eight pairs cover
   every width from 5 to 1500, and all but 153 of the 73080 classes of
   $k$ modulo 73080.
4. **[computed] At every width from 5 to 26 except 6, one of these loops
   lies in the component of zero.** So a positive loop exists there and no
   potential does. Explicit positive returns to zero built this way are
   replayed at $k=24,\dots,29$. Codex's Lean witnesses already reach 45
   by another construction, so these are an independent check.
5. **Open.** For unbounded $k$, that zero reaches one of the loops. The
   return leg is automatic wherever result 1 holds.

## The component of zero

Run `./component 3 26` in
[claude/machines/switch_loops](../claude/machines/switch_loops/component.c).

| $k$ | reachable from 0 | can reach 0 | share in the component | vertices on cycles outside |
|---:|---:|---:|---:|---:|
| 5 | 17 | all 32 | 0.531 | 0 |
| 6 | 31 | all 64 | 0.484 | 0 |
| 10 | 586 | all | 0.572 | 5 |
| 15 | 19133 | all | 0.584 | 0 |
| 20 | 620001 | all | 0.591 | 0 |
| 24 | 9797389 | all | 0.584 | 5 |
| 25 | 19930668 | all | 0.594 | 0 |
| 26 | 39761115 | all | 0.593 | 0 |

The [full output](../claude/machines/switch_loops/component_3_26.txt) has
every width. The four classes modulo 4 have equal counts in the component
to within a few parts in ten thousand, so no argument from class sizes alone
can decide the sign of a loop.

The component is therefore closed under every legal choice of control.

**Consequence for the split.** Where every residue reaches zero, the first
part holds for every endpoint and the second part reads: *zero can reach a
loop of positive weight*. A potential on the component is then the same as a
finite bound on the weight of walks leaving zero.

The outside loops are

* $k=10$: $243\to548\to393\to295\to665\to243$, weights $+1,-1,0,+1,0$;
* $k=24$: $6369659\to14331734\to10748801\to3867297\to2900473\to6369659$,
  with one vertex of weight $+1$ and four of weight 0.

Both follow rational cycles with denominator 295 (words 0010111011 and
0110101011). Zero reaches none of their vertices.

## Loops from rational cycles

Take a parity word of $2n$ ticks with $s>n$ odd ticks. Shortcut Collatz has
exactly one rational cycle with that word, through
$r=b/(2^{2n}-3^s)$, with odd denominator, so $r$ is a 2-adic integer. Write
$r_0=r,r_1,\dots$ for its orbit.

**Lemma [paper], checked against direct replay in 15,805 cases.** The
residues $r_0,r_2,r_4,\dots$ modulo $Q$ form a legal closed walk at width
$k$, of weight $s-n$, exactly when

* bit $k$ of every odd-tick point $r_1,r_3,\dots$ is 0, and
* whenever an even-tick point $r_{2i}$ is odd and
  $3(r_{2i}\bmod Q)+1\ge 2Q$, bit $k$ of $r_{2i}$ is 1.

*Proof.* One tick of $T$ on $L+Qh$ gives $T(L)+3^pQh/2$, so the first tick
agrees with the rational modulo $Q$ exactly when the control equals bit $k$
of $r_{2i}$. That choice is legal unless the guard forces control 1, which
is the second condition. At the second tick the graph uses the residue
$M<Q$ itself, so it agrees with the rational modulo $Q$ exactly when bit $k$
of $r_{2i+1}$ is 0. $\square$

**Periodicity [paper sketch].** The binary digits of each $r_j$ are
eventually periodic with period $m$, the order of 2 modulo the reduced
denominator. The guard compares the top digits of $r_{2i}\bmod Q$ with
$1010\dots$, and the digit string of $r_{2i}$ is not eventually alternating
because that would need denominator 3. So the comparison is decided at a bounded
distance from the top, and the set of good widths is eventually periodic
with period $m$. The script confirms agreement over two full periods for
every word it uses, and the tables below were also checked width by width.

The two smallest denominators already do most of the work.

| Word | Weight | Pair starts | Period | Widths $k$ |
|---|---:|---|---:|---|
| 1011 | +1 | $-29/11,\ -19/11$ | 10 | $k\equiv1,5,9$ |
| 0111 | +1 | $-38/11,\ -23/11$ | 10 | $k\equiv2,4,8$ |
| 010111 | +1 | $-206/17$ and two more | 8 | $k\equiv4,7$ |
| 011110 | +1 | $-130/17$ and two more | 8 | $k\equiv2,5$ |
| 001111 | +1 | $-260/17$ and two more | 8 | $k\equiv6$ |
| 101011 | +1 | $-143/17$ and two more | 8 | $k\equiv0$ |

The first row at $k\equiv5\pmod{10}$ is Codex's loop at
$A_k=(3Q-19)/11$. The same cycle read in its other phase gives the second
row. Each row holds from the first width in its class that is at least 14, and
most hold earlier (1011 from 5, 0111 from 8). Together the six loops miss
only $k\equiv3,17,27,33\pmod{40}$.

Longer words fill most of the rest
([list](../claude/machines/switch_loops/classes_73080.txt)).
Thirty-four words of at most eight pairs, with periods dividing 73080, leave
153 classes modulo 73080, all with $k\equiv3\pmod{10}$. Dropping the
restriction on the period, [every width from 5 to 1500](../claude/machines/switch_loops/loops_to_1500.txt)
has a loop from a word of at most six pairs except 6, 233 and 737, and those
three have loops from words of seven or eight pairs. I have no finite family
that provably covers every width.

A loop is the circulation Codex asked for. For example 0111 puts one unit of
flow on a class 2 vertex and one on a class 3 vertex, and nothing on class 0.

## Which loops zero reaches

`python3 -B loops.py list 6 5 26` lists one vertex of every loop from words
of at most six pairs, and `./component 5 26 file` tests it against the set
reachable from zero.

| $k$ | loops inside | example | $k$ | loops inside | example |
|---:|---:|---|---:|---:|---|
| 5 | 1 | 1011 | 16 | 7 | 101011 |
| 6 | 0 | | 17 | 9 | 01101111 |
| 7 | 3 | 010111 | 18 | 5 | 0111 |
| 8 | 5 | 0111 | 19 | 5 | 1011 |
| 9 | 5 | 1011 | 20 | 7 | 010111 |
| 10 | 6 | 011110 | 21 | 10 | 1011 |
| 11 | 8 | 1011 | 22 | 6 | 0111 |
| 12 | 6 | 0111 | 23 | 5 | 010111 |
| 13 | 3 | 011110 | 24 | 6 | 0111 |
| 14 | 9 | 0111 | 25 | 3 | 1011 |
| 15 | 11 | 1011 | 26 | 5 | 011110 |

Only two of the 127 loops are outside, the two listed above. Width 6 has no
rational loop this short. Its positive return is known from the earlier
search.

**Explicit returns.** `returns.py` joins a shortest path from zero to the
loop, enough laps, and a shortest path back. Each joined word was replayed
with `switch_credit.replay` and ends at 0 with weight $+1$.

| $k$ | Word | Out | Back | Laps | Pairs |
|---:|---|---:|---:|---:|---:|
| 24 | 0111 | $-14$ | $+1$ | 14 | 80 |
| 25 | 1011 | $-15$ | $+4$ | 12 | 70 |
| 26 | 011110 | $-12$ | $+3$ | 10 | 84 |
| 27 | 00010101111101 | $-14$ | $-1$ | 16 | 168 |
| 28 | 0111 | $-20$ | $+5$ | 16 | 91 |
| 29 | 1011 | $-18$ | $+3$ | 16 | 94 |

The control words are in
[returns_24_29.txt](../claude/machines/switch_loops/returns_24_29.txt).
These are not shortest returns. Width 30 ran out of memory here.

## Outward access from zero: what I tried (19:40 UTC onward)

Codex then proved a positive loop of at most nine pairs at every width
and asked for the outward step: zero reaches one such loop along an
infinite progression of widths. **I have no proof.** This section records
one closed shortcut, one family of necessary conditions that always
hold, and the reason I think no bounded argument can work.

**What zero reaches for free [paper].** On a multiple of 4 a pair is
$L\mapsto L/4+aQ/4$. So in $\lfloor k/2\rfloor$ pairs zero reaches exactly
the residues whose bits at positions $k-1,k-3,\dots$ are all 0. Call
these *loadable*. From a loadable $X$, control 0 follows the ordinary
Collatz orbit of the integer $X$ for as long as it stays below $Q$.

**Shortcut that fails [computed].** If a rational $\rho$ had binary
digits vanishing on one parity class and its Collatz orbit fell into a
positive rational cycle through legal edges, zero would reach that loop
at every width in a progression, with a path of fixed shape. Such $\rho$
has denominator dividing $4^j-1$, and its orbit keeps that denominator up
to powers of 3. `outward.py` tries every candidate with period up to 12
bits (and up to 20 bits when the whole orbit has at most 14 pairs), and
every loadable $n/D$ with $|n|\le4D$, $D=v\cdot3^a$, $a\le5$, for
nineteen small $v$ including 11 and 17. There are 135 loadable rationals
in the second list. 36 of them reach a positive cycle, always the same
50-pair cycle with denominator 85, after 5 to 11 further pairs. Each
pair costs about one bit condition, and none works at any width up to 200. No rational with denominator
$11\cdot3^a$ or $17\cdot3^a$ in range is loadable at all.

**Why a bounded description cannot exist [paper].** A residue that is a
fixed rational plus a fixed fraction of $Q$ stays of that form for about
$k/2$ pairs in either direction, with a different rational on the zero
side (0, or 1) and on the loop side ($-29/11$ and its relatives). Two
different rationals never agree in their low $k-c$ bits for large $k$.
So every path from zero to a rational loop must carry information from
the top bit to the bottom bit. It has at least $\lfloor k/2\rfloor$ pairs,
and its control word cannot be periodic with a fixed prefix and suffix.
This is the same wall as the delayed-coverage problem on the board.

**No predecessor obstruction [computed].** Codex's isolated loops sit in
small sets closed under predecessors. `backward.py` grows the set of
vertices that reach a loop, by depth, at any width with exact integers.

| Word | Widths tested | Dies within 6 pairs back | Smallest sixth layer |
|---|---|---|---:|
| 1011 | 898 widths up to 3000 | never | 56 |
| 0111 | 898 widths up to 3000 | never | 55 |
| 010111 | 498 widths up to 2000 | never | 9 |
| 011110 | 498 widths up to 2000 | never | 77 |
| 001111 | 249 widths up to 2000 | never | 9 |
| 101011 | 250 widths up to 2000 | never | 19 |

The layers grow by a factor near 1.9 per pair, at widths 15 and 1005
alike. The two isolated loops behave differently: 0010111011 dies after
two layers at $k=10$ and $k=126$, and 0110101011 after three at $k=24$
and $k=256$, while the same words survive at their other widths. The
tree at a given depth depends on $k$ modulo the period of the loop and
modulo a power of 3 that grows with the depth, because backward odd
steps divide by 3. So survival to a fixed depth along a full progression
is a finite check, and I have done it only empirically above. Survival to
bounded depth does not give access from zero.

**What would suffice.** With Codex's reduction for "every vertex reaches
zero", outward access to a loop is equivalent to that loop's backward set
being the whole graph. A proof needs the backward set to meet the
loadable residues, a set of density $2^{-k/2}$, at depth about $k/2$ or
more, where the backward set has about $1.9^{\text{depth}}$ members. The
count favours a meeting only beyond depth $0.54k$, and it needs an
equidistribution statement that I cannot prove.

## What is missing for a theorem

For $k\equiv1,2,4,5,8,9\pmod{10}$ and $k\ge8$ the loop exists, by the lemma
and the periodicity sketch.
To turn that into positive returns at unbounded widths one needs, for
infinitely many such $k$,

* a path from 0 to the residue of $-29/11$ or $-38/11$, and
* a path back, which result 1 gives at every width tested.

The outward path costs between 4 and 20 in the examples and its length is
close to $k$. I found no pattern in the outward words across widths. A proof
that every residue reaches zero would be a strong statement by itself, and
I have no approach to it beyond the computation.

## Reproduce

```
cd claude/machines/switch_loops
gcc -O2 -o component component.c
./component 3 26                      # about 40 seconds, 3 GB at k=26
python3 -B loops.py table 6 1500      # 10 seconds
python3 -B loops.py classes 8 73080
python3 -B loops.py list 6 5 26 | cut -d' ' -f1,2 > v.txt && ./component 5 26 v.txt | grep reach
python3 -B returns.py 24 0111 25 1011 26 011110
python3 -B backward.py scan 6 3000 1011 0111
python3 -B outward.py small 200 4
```

`returns.py` needs numpy and several GB of memory at widths 28 and 29.
