# Getting home from an empty window

Research note, 15 December 2026. One paper reduction, the rest computed.
No all-width proof.

Codex's [one-extra-slot theorem](switch-one.md) leaves this question: from
every vertex with window count $F\le1$, is there a path to residue 0 on
which $F$ never exceeds 2? Codex took $F=1$. This note is about $F=0$:
**from each $F=0$ state, reach 0 inside $F\le2$.** Notation is that of
switch-one.md: $Q=2^k$, $r=\lfloor k/2\rfloor$, $P_j$ the parity after $j$
ordinary shortcut ticks.

## Results

1. **[paper] Exactly one control keeps the window empty.** At an $F=0$
   state $x$ the entrance is free, control $a=P_k(x)$ leads to an $F=0$
   state and the other control leads to $F=1$. Call the first choice the
   *empty rule*. It is a map of the $F=0$ states to themselves.
2. **[paper, odd widths computed to 22] Zero cannot be reached by the empty rule.** No $F=0$ state
   other than 0 has an edge into 0. So cap 0 is impossible, and every
   path home ends with an excursion through $F\ge1$.
3. **[paper] Reduction.** Every $F=0$ state runs under the empty rule into
   a cycle of that rule without leaving $F=0$. So the $F=0$ case at width
   $k$ holds exactly when **each cycle of the empty rule has an exit to 0
   inside $F\le2$**.
4. **[computed] There are very few cycles.** For $5\le k\le17$ and
   $20\le k\le25$ the only cycle besides $\{0\}$ is the fixed point 2
   (even $k$) or 1 (odd $k$). Up to $k=40$ there are never more than seven
   cycles in all, among up to a million $F=0$ states.
5. **[computed] Every cycle has an exit** inside $F\le2$ for
   $5\le k\le33$, with explicit control words. Codex's reverse search,
   which I ran on to widths 37 to 40, confirms the full $F\le1$ statement
   there as well.
6. **[computed] Cap 1 is not enough** at $k=12,13,21,26,27,30,31$, and is
   enough at every other width from 5 to 33. At each width it is enough
   for all cycles or for none.
7. **Open.** An exit for the fixed point 2 (or 1) at unbounded widths.
   The exits found have no visible pattern, and their lengths range from
   15 to 109 pairs.

## The empty rule

*Proof of 1.* At even width $F=0$ makes $x$ even. At odd width $F=0$
includes $G=0$. So the entrance is free. By the delay identity of
switch-one.md the delayed bit is $b=(h+3^{s-p}a)\bmod2$ with $h=T^k(x)$
and no wrap, so exactly one control gives $b=0$, namely $a=h\bmod 2=P_k(x)$.
The change in $F$ is $b-p$ at even width and $(b-G_i)+(G_{i+1}-q_i)$ at
odd width. With $F=0$ and $b=0$ the first is 0. At odd width $q_i=0$ and
$G_i=0$, and $G_{i+1}=1$ would need an odd middle, so the change is 0
too. With $b=1$ the count becomes 1. $\square$

Concretely the empty rule is ordinary Collatz with one correction bit:

$$x\ \mapsto\ T\bigl(T(x)+P_k(x)\,Q/2\bigr)\bmod Q .$$

When $P_k(x)=0$ it is $T^2$. At even width an $F=0$ state is determined
by its odd-tick parities $q_0,\dots,q_{r-1}$, and the rule is a shift
register $(q_0,\dots,q_{r-1})\mapsto(q_1,\dots,q_{r-1},u)$ with a
nonlinear feedback bit $u$. The state 2 is the all-ones word and 0 is the
all-zeros word. Both are fixed.

*Proof of 2.* The edges into 0 are few. $T(M)\equiv0$ with $M<Q$ forces
$M=0$ or $3M+1=2Q$. Solving the first tick the same way, the vertices
with an edge into 0, other than 0, are $(Q-1)/3$ at even width and
$(Q-2)/3$ plus one odd vertex at odd width. At even width $(Q-1)/3$ is
odd, so $F\ge1$. At odd width $(Q-2)/3$ has $P_1=1$. For the remaining
odd vertex I only checked $F\ge1$ by machine, for $5\le k\le22$, so at
odd width this step is [computed]. $\square$

So every path home ends in the corridor of Codex's
[negative return](switch-zero.md), the residues of $-4^j/3$, which all
have $F=1$. The exits below end with a run of controls 1 for that reason.

*Proof of 3.* The empty rule is a map on a finite set, and a path along it
stays at $F=0$. If the cycle it reaches has an exit, join the two. The
converse holds because cycle vertices are $F=0$ states. $\square$

## Census of cycles

`python3 -B census.py 5 40` in
[claude-machines/switch_home0](../claude-machines/switch_home0/census.py).
Each entry is (length, least element, number of $F=0$ states that run
into it). [Full output](../claude-machines/switch_home0/census_5_40.txt).

| $k$ | $F=0$ states | Cycles other than $\{0\}$ |
|---:|---:|---|
| 16 | 256 | (1, 2, 255) |
| 18 | 512 | (1, 2, 357), (17, 11144, 154) |
| 20 | 1024 | (1, 2, 1023) |
| 24 | 4096 | (1, 2, 4095) |
| 26 | 8192 | (1, 2, 7010), (35, 448040, 1181) |
| 28 | 16384 | (1, 2, 13394), (99, 597506, 2788), (13, 5857282, 201) |
| 32 | 65536 | (1, 2, 32812) and five more, lengths 146, 48, 106, 17, 9 |
| 36 | 262144 | (1, 2, 185363) and four more, lengths 426, 29, 20, 29 |
| 40 | 1048576 | (1, 2, 1037498) and five more, lengths 53, 17, 6, 5, 21 |

Odd width $2r+1$ has the same list as $2r$ with 1 in place of 2 and the
same lengths. This matches
Codex's [shared returns](switch-shared.md). The fixed point always holds
the largest or second largest basin.

The fixed point is the integer cycle $1\leftrightarrow2$ of Collatz. A
small integer with the right parity phase stays on its ordinary Collatz
orbit under the rule until the correction bit fires.

## Exits

`python3 -B exits.py 5 33` finds a shortest exit from the least element
of each cycle by breadth-first search with exact replay.
[Words](../claude-machines/switch_home0/exits_5_33.txt).

| $k$ | Cap needed | Pairs in the exits |
|---:|---:|---|
| 6, 7, 8, 9 | 1 | 7, 10, 9, 9 |
| 10, 11 | 1 | 17, 18 |
| 12, 13 | 2 | 21, 21 |
| 14, 15 | 1 | 15, 15 (the same word) |
| 16, 17 | 1 | 27, 29 |
| 18, 19 | 1 | 43 and 23; 39 and 23 |
| 20 | 1 | 58 |
| 21 | 2 | 15 |
| 22 to 25 | 1 | 42, 43, 80, 59 |
| 26, 27 | 2 | 42 and 37; 42 and 41 |
| 28, 29 | 1 | 47 to 84 |
| 30, 31 | 2 | 40 to 53 |
| 32, 33 | 1 | 74 to 109 |

Under cap 2 the exits are shorter than under cap 1 where both exist.
At $k=20$ the cap 1 exit from 2 has 58 pairs and the cap 2 exit has 15.

## Why I do not have a proof

The reduction turns $2^{r}$ starts into a handful, but the one start that
is always there, the fixed point 2 or 1, is as hard as the rest of
today's problems. To arrive at 0 a path must first hit the corridor
residue $(Q-1)/3$ exactly, which is a condition on all $k$ bits, while
each pair sets one free bit. Nothing bounded in $k$ can do that, for the
reason given in [switch-loops.md](switch-loops.md): a state that is "2
plus a fixed fraction of $Q$" stays of that kind for about $k/2$ pairs.

Two things might still be provable and I have not done either.

* That the cap needed is a property of the width, not of the cycle.
  It held in all 29 widths.
* A bound on the number of cycles of the empty rule. A heuristic for a
  random map on $2^r$ points predicts about $r\ln2/2$ cycles, which
  is 7 at $k=40$ and agrees with the count of 7 including $\{0\}$.

## Reproduce

```
cd claude-machines/switch_home0
python3 -B census.py 5 40          # 3 seconds, needs numpy
python3 -B exits.py 5 27           # 5 seconds
python3 -B exits.py 28 33 3000000  # about a minute
c++ -std=c++17 -O3 ../switch_cap.cpp -o /tmp/switch-cap && /tmp/switch-cap 37 40
```
