# How much of the next count does the past determine?

28 December 2026 · [Overview and replay](11286-escape.md) · [Construct examples](../experiments/SmallMachine11286Profiles.py)

Let $F$ be machine 11286. In its [three-state scan](11286-boundary-cycles.md#why-a-boundary-gives-a-finite-search), count one event whenever the state entering bit $i$ is C and the input bit at $i+1$ is one. Bits are numbered from zero at the low end. Call the count $D(x)$ and put $D_i=D(F^i x)$. Each observation starts with a fresh scanner in A. The first is at time zero.

**Five observations are exactly enough to give a finite upper bound on the next count.** No four observations do. Yet for every fixed horizon and any desired integer sequence, adding a sufficiently large common constant makes that exact sequence realizable on some input. Consequently even an arbitrarily long fixed history of these counts cannot give a globally monotone, nonconstant polynomial ranking.

The five-observation threshold, sharp inequality and explicit families below are **kernel checked**. The arbitrary-horizon theorem and its consequences are **written proofs**. None decides the fate of any particular nonperiodic candidate.

## Five completely free observations

For any nonnegative integers $a,b,c,d,e$ and any lower bound on the input, there exists a larger input whose first five counts are exactly $(a,b,c,d,e)$. Here is the seed, written **low bit first**. Exponents denote repetition, including zero repetitions. Increase $m$ to increase the input without affecting the five counts.

```text
11101 (011101)^m 0111000100 (01100000100)^e 00
(111100)^a 000 (10100000)^b (111000)^c (100000)^d
```

For example, $a=b=c=d=e=m=0$ gives 4567. To change just the fifth count from zero to one, insert one copy of `01100000100` at the indicated position.

Run five scanners in parallel. The first begins at column zero. Each following scanner starts one column later because the previous one drops its first emission. In each layer record the scanner state and whether C processed the preceding bit. The five possible modes are A, B, C, B just after C, and A just after C, coded 0 through 4. Reading a one in mode 3 or 4 contributes one to that layer's count. Continue with the genuine scanner rule after every event.

| Low-first input | Modes before | Modes after | Contribution |
|---|---|---|---|
| `11101` | staggered start | 11411 | zero |
| `011101` | 11411 | 11411 | zero |
| `0111000100` | 11411 | 03000 | zero |
| `01100000100` | 03000 | 03000 | fifth only |
| `00` | 03000 | 00020 | zero |
| `111100` | 00020 | 00020 | first only |
| `000` | 00020 | 00000 | zero |
| `10100000` | 00000 | 00000 | second only |
| `111000` | 00000 | 00000 | third only |
| `100000` | 00000 | 00000 | fourth only |

At the end all modes are zero, so high zero padding contributes nothing. [Lean's `five`](../lean/SmallMachine11286Freedom.lean) checks the formula including the discarded bits and proves it for all six exponents.

A consequence is that **every** globally nondecreasing score of four successive counts is constant, even if tested only on inputs above some cutoff. Every four-tuple can shift left and append any one count. In four such comparisons one can get from any tuple to any other, in either direction. The comparisons can use different seeds. See `constant_price`.

## The sharp sixth-count law

For every input, including zero,

$$
2D_5\ \le\ 6+9(D_0+D_1+D_2+D_3+D_4).
$$

Thus five zeros permit at most three events next. The input 570 gives $(0,0,0,0,0,3)$. Even a bound with an arbitrary fixed additive constant needs a multiplier of at least $9/2$ on the sum. For every $n\ge0$ the following word gives $(n+1,n+1,0,0,0,9n+1)$.

```text
101111110 (101110101110001000000000100110110)^n
```

In reverse, there is **no finite bound** on the first count from the next five. This word gives $(n+1,0,0,0,0,0)$.

```text
0011110 (011110)^n
```

In fact no fixed number of future counts suffices. Iterating the forward bound gives a finite list of possibilities for each fixed additional horizon starting from the five zeros. Some one future tuple must therefore accompany arbitrarily large first counts.

**How the upper bound was found.** Use six staggered layers and charge each observed event $-9$ in the first five layers and $+2$ in the last. Every bit is an edge of a graph on 463 reachable configurations, including partially started stacks. For each configuration $q$, store a potential $h(q)$ equal to the maximum cost found on a path from the start. Only three facts need checking. The initial potential is zero. On every edge of cost $w$ from $u$ to $v$, $h(v)\ge h(u)+w$. Finally the potential plus the remaining cost of processing all high zeros is at most six. Telescoping proves the inequality, with no width bound. [Lean](../lean/SmallMachine11286Prediction.lean) checks the table, both edges of every row, every terminal cost, the transfer to the real tick and both infinite witness families. The [Python script](../experiments/SmallMachine11286Profiles.py) regenerates the same potential.

## Any finite pattern after a common shift

**Theorem.** For every $h\ge1$ and every $v\in\mathbb Z^h$ there is an integer $N_0(v)$ such that for **every** integer $N\ge N_0(v)$ there is a finite input $x$ with

$$
(D_0,\ldots,D_{h-1})=N\mathbf 1+v.
$$

No rescaling of differences is necessary. For instance the [example program](../experiments/SmallMachine11286Profiles.py) constructs 26905687597734363744676480 with profile $(4,5,4,6,4,4,5,4)$. This theorem does not specify the least shift. The shift and the input may change when the horizon changes.

The proof has two parts. First show that signed combinations of finite scans produce every integer vector. Then use a balanced flow to turn those combinations into actual binary words.

### 1. Remove the stagger by padding

Use $A$ for the **raw** scan of 11286 from state A, without dropping any output. This is distinct from the intermediate map $R$ in the [overview](11286-escape.md). Since $A(2x)=2A(x)$ and $D(2x)=D(x)$, the ordinary input $2^{h-1}z$ gives exactly the profile

$$
V(z)=(D(z),D(Az),\ldots,D(A^{h-1}z)).
$$

Indeed at time $i<h$ the integer is $2^{h-1-i}A^i z$. Extra low zeros are harmless. Also $V(u+2^k v)=V(u)+V(v)$ for sufficiently large $k$ depending on $u,h$. Give the scans of $u$ enough high zeros to return every layer to the fresh state. Each layer needs at most two zero inputs after the lower layers settle. Thus a gap of $2h$ zeros suffices, and the scans of $v$ then start afresh.

### 2. A word with one varying coordinate

Let $z_m$ have scan word `(011110)^m`. Each copy starts and ends in A, contributes exactly one event and emits `010111`. Thus $D(z_m)=m$. For every fixed $j\ge1$, $D(A^j z_m)$ is **eventually constant** in $m$.

Here is the small check behind the last assertion. For any rotation of `101110` and any of the three starting states, the state at the end of the second copy has stabilized. Each subsequent copy ends in that state, contributes no events, including across the seam, and emits the rotation two positions to the left.

| Input | Stable end state | Stable output |
|---|---|---|
| `101110` | A | `111010` |
| `011101` | B | `110101` |
| `111010` | A | `101011` |
| `110101` | B | `010111` |
| `101011` | C | `101110` |
| `010111` | A | `011101` |

This is direct substitution in the scanner table. The [example program](../experiments/SmallMachine11286Profiles.py) checks all 18 cases. Inductively the word at each positive layer has a fixed initial piece, $m-O_j(1)$ copies of a single rotation with the number of discarded copies fixed, and a fixed final piece including any flush. Padding zeros at the high end may be retained. Once there are enough copies, adding another one changes neither end nor the event count. In particular, $V(z_{m+1})-V(z_m)$ is exactly the first unit vector for all sufficiently large $m$. Both words have even Hamming weight.

### 3. The integer span is full

Let $L$ be the additive subgroup generated by the profiles $V(z)$. If $L$ is proper, use the images of the coordinate unit vectors in the nonzero abelian group $\mathbb Z^h/L$ as coefficients. This gives a nontrivial relation

$$
\sum_{i=0}^{r} c_i D(A^i z)=0\qquad\text{for every }z,
$$

where multiplication by an integer means repeated addition in that group. Choose a nontrivial relation of shortest length over this same quotient group, with $c_r\ne0$. The preceding difference of profiles forces $c_0=0$, so $r\ge1$. Set $g(y)=\sum_{i=1}^r c_i D(A^{i-1} y)$. Then $g(Az)=0$ for every $z$.

The [raw image theorem](../lean/SmallMachinePermutation.lean) says the image of $A$ consists of **all** even-Hamming-weight integers. Hence $g$ vanishes on them. For a word $y$ of odd weight, append a distant one. Additivity of separated scans gives $g(y)+g(1)=0$. All odd-weight words therefore have one common value. Applying the difference of the two even-weight words $z_{m+1},z_m$ to $g$ also forces $c_1=0$.

If $r=1$ this is already a contradiction. Otherwise $g(y)=f(Ay)$ for a shorter linear combination $f$. For odd $k$ let $y_k$ be the preimage of $1+2^k$ under $A$. Decoding its low one takes A to B. Each pair of intervening zeros decodes as `10` and returns to B, and the high one decodes as zero, returning to A. Thus $y_k$ has $1+(k-1)/2$ ones. These weights have opposite parity for $k=4t+1$ and $k=4t+3$. For large $t$, separation gives the **same** $g(y_k)=f(1+2^k)=2f(1)$ for both. One must be zero, hence both are. So $g$ vanishes everywhere, contrary to minimality. This proves $L=\mathbb Z^h$, including possible divisibility obstructions.

### 4. Turn signed combinations into one input

Run $h$ raw layers simultaneously, tracking the five modes above. Keep all configurations reachable from the all-A start. Every configuration returns to the start under sufficiently many zeros. Thus this finite directed graph is strongly connected. A closed walk at the start reads a word with profile given by the sum of its edge vectors. Conversely every $V(z)$ is such a walk after zero padding.

Give both outgoing edges probability $1/2$. The finite irreducible chain has a positive stationary distribution. It is rational by the stationary linear equations with rational coefficients and normalization. Each layer sees a fair bit conditional on the old joint configuration because each earlier emission is a permutation of the current bit. In stationarity the proportions of A, B, C in any layer are $(1/2,1/3,1/6)$ by the three-state table. A pending event has probability $1/6$, and the next input is fair. Thus the mean charge vector per column is $\mathbf 1/12$.

Clear denominators of the stationary **edge** flows, including the factor $1/2$. This gives a positive integer circulation $C$ with total vector $d\mathbf 1$ for some positive integer $d$. A circulation assigns equal total incoming and outgoing multiplicity at every vertex.

For each residue $0\le r<d$, the full span gives a signed integer sum of closed walks with vector $v+r\mathbf 1$. Its signed edge multiplicities are balanced. Adding $qC$ for all sufficiently large $q$ makes every edge multiplicity strictly positive. The resulting connected balanced multigraph has an Euler circuit from the all-A vertex. Reading its bits realizes $v+(qd+r)\mathbf 1$. Taking the largest of the finitely many necessary lower bounds proves the theorem for **all** sufficiently large shifts.

## Consequences for proof techniques

* **No affine contraction at any fixed horizon.** If $D_h\le c+\sum_{i<h} a_i D_i$ for all sufficiently large inputs with fixed real coefficients, then $\sum a_i>1$. Arbitrarily large constant profiles rule out a smaller sum. When the sum is one, prescribe a last coordinate larger than the common value of its predecessors by more than $c$. The same reasoning works for a maximum of finitely many such bounds with all coefficient sums at most one.
* **No globally monotone nonconstant polynomial.** Let $P$ act on $h$ consecutive counts. Suppose $P$ never falls under a tick for all sufficiently large inputs. Fix two integer tuples $u,v$ of length $h$. Apply the theorem at length $2h$ to both concatenations $(u,v)$ and $(v,u)$ with the same large shift. The first $h$ comparisons on each input are above the cutoff, since the counts go to infinity and every bounded set of integers has bounded counts. Chaining gives $P(N\mathbf1+u)=P(N\mathbf1+v)$ for every sufficiently large $N$. If $P$ is a real polynomial, equality extends to $N=0$ and $P$ is constant on the integer grid, hence identically constant. Reversing all comparisons gives the same conclusion.
* **Even an arbitrary score cannot have finite sublevel sets.** Take $u=0$ and $v=\mathbf1$ in that argument. Any such monotone score is eventually constant along the whole diagonal, in either direction of monotonicity. This also rules out a score that tends to infinity whenever all the counts do. It permits scores which are constant near the diagonal and vary elsewhere.
* **The direction of time really matters.** The first five counts impose a finite bound on the sixth. In the other direction arbitrarily large counts can disappear at once. That asymmetry coexists with complete freedom of the finite differences at a sufficiently high common level.

The proof addresses a specific observation of 11286. It places no restriction on scores using other features of the actual bits, on an invariant required only along one orbit, or on a growing history. It gives no way to choose **one finite input** that realizes an infinite prescribed sequence. That quantifier is the remaining difficulty for escape.
