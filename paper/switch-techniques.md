# Other techniques for the all-width steps: first tests

Research note, 15 December 2026. Computed evidence and pointers. No
proof.

Every argument so far for the two open steps (0 reaches a positive loop,
and every vertex reaches 0) builds a path bit by bit, with one free bit
per pair against $k$ bits to fix. This note tests two approaches that do
not build the path, on the [low pair graph](switch-summary.md), and
records where the literature might help.

## Results

1. **[computed] No permutive coordinate.** In parity coordinates a pair
   sends the word $(p_0,\dots,p_{k-1})$ to $(p_2,\dots,p_{k-1},b,u)$.
   The control always flips $b$. No single input, control or letter,
   always flips the forced letter $u$. For $k=8$ to 16 each one flips it
   close to half the time, apart from $p_0$ (one sixth). So connectivity
   does not follow from a de Bruijn argument.
2. **[computed] A uniform spectral gap.** On the component of 0 the
   adjacency matrix has top eigenvalue about 1.92 and second eigenvalue
   about 1.39 to 1.43, for every $k$ from 9 to 18. The ratio stays
   between 0.72 and 0.75 and does not drift with $k$. The second
   eigenvalue is close to $\sqrt2$, the value expected for a random
   digraph with two edges out of each vertex.
3. **[computed] Walks from a vertex are distinct for $\lfloor k/2\rfloor$
   pairs and then spread like a random graph.** No two vertices are
   joined by two different walks of at most $\lfloor k/2\rfloor$ pairs.
   After $k$ pairs a typical vertex reaches about 58 percent of the
   component. By about $1.5k$ pairs every vertex reaches more than half
   and is reached from more than half, so any two vertices are joined
   within about $3k$ pairs ($k=8,10,12,13$).
4. **Reading.** The graph looks like a random two-out digraph on the
   component, and the forced letter looks like a fair coin. That is why
   returns exist at every width tested. A proof along these lines would
   be a proof of pseudorandomness of the forced letter, not a
   construction.

## 1. Permutivity

`python3 -B claude/machines/switch_mixing/permutive.py 8 16`. For each
vertex and control the script reads $b$ and $u$ off the successor's
parity word and checks that the rest of the word is the old one shifted
by two. For each input it then flips that input alone and counts how
often each output flips.

| Input flipped | Share of flips of $b$ | Share of flips of $u$ |
|---|---:|---:|
| control $a$ | 1.000 | 0.499 |
| $p_0$ | 0.333 | 0.166 |
| $p_1$ | 0.444 | 0.472 |
| $p_i$, $i\ge5$ | 0.48 to 0.51 | 0.47 to 0.53 |

(Values at $k=16$. They are stable from $k=12$.) The exact thirds and
sixths at $p_0$ are probably provable and are the only visible structure.

## 2. Spectral gap

`python3 -B claude/machines/switch_mixing/gap.py 6 18`.

| $k$ | Vertices | $\lambda_1$ | $|\lambda_2|$ | Ratio | Random walk $|\lambda_2|$ |
|---:|---:|---:|---:|---:|---:|
| 9 | 293 | 1.942 | 1.433 | 0.738 | 0.733 |
| 12 | 2410 | 1.923 | 1.391 | 0.723 | 0.734 |
| 15 | 19133 | 1.925 | 1.420 | 0.738 | 0.743 |
| 18 | 153294 | 1.922 | 1.391 | 0.724 | 0.736 |

$\lambda_1$ agrees with the growth 1.92 per pair that the second
instance measured for closed walks. With a gap of this size the number of
closed walks at 0 with $N$ pairs is governed by $\lambda_1^N$ once
$0.74^N$ falls below the weight of vertex 0 in the top eigenvectors,
which is at $N$ near $2.2k$ if that weight is about $2^{-k}$. The
shortest profitable walks found so far have about $1.9k$ pairs.

The tilted matrix, with each edge counted as $e^{\theta w}$, has top
eigenvalue 3.11 at $\theta=-1$ and 2.34 at $\theta=+1$ at $k=18$. Growth of this
eigenvalue in both directions of $\theta$ is what cycles of both signs
look like spectrally.

## 3. Balls

`tree.py` and `balls.py`. The largest number of $N$-pair walks between
two vertices is 1 for $N\le\lfloor k/2\rfloor$ and then 2, 4, 7, 12, 21
at $k=10$. This matches the paper reason in
[switch-loops.md](switch-loops.md): two control words that differ leave a
perturbation at the top which cannot be cancelled before it reaches the
bottom.

| $k$ | Forward ball at $N=k$, least and median | Backward ball at $N=k$, least and median | First $N$ with every ball above one half |
|---:|---|---|---:|
| 8 | 0.35, 0.67 | 0.07, 0.68 | 12 |
| 10 | 0.20, 0.61 | 0.007, 0.63 | 18 |
| 12 | 0.14, 0.58 | 0.010, 0.58 | 19 |
| 13 | 0.17, 0.57 | 0.008, 0.58 | 20 |

Shares are of the component of 0. The backward balls are the slow ones.
A few vertices have very few ancestors at depth $k$.

## 4. What a proof would need

**Pigeonhole route.** If every forward ball of radius $N$ covers more
than half the component, and every backward ball too, then everything in
the component is joined in $2N$ pairs, with no path constructed. A lower
bound on a ball is an upper bound on collisions: pairs of control words
from the same start with the same endpoint. For $N\le k/2$ there are
none. For $N$ near $k$ a collision is a solution of an explicit
congruence in the controls, and what is needed is that such solutions
number about $2^{2N}/2^k$, not many more.

**Trace route.** A bound on $\mathrm{tr}\,A^N(A^{\mathsf T})^N$ of the
same collision type would give the spectral gap directly.

Either is an equidistribution statement for the forced letter. It is
weaker than exact control of a path, because it is an average over all
control words, and averages are where exponential-sum methods work.
I have not attempted it.

## 5. Literature check (read 15 December 2026, 22:30 UTC)

I read the papers below through fetched copies, so statements are as
reported from the text, not checked line by line. Theorem numbers are
theirs.

### 5.1 The exact frame: a subgraph of a De Bruijn graph

Laarhoven and de Weger, *The Collatz conjecture and De Bruijn graphs*
(arXiv 1209.3495), Theorem 2.1: the graph $C(k)$ on residues modulo $2^k$
with edges $x\to (T(x)+cQ/2)\bmod Q$, $c\in\{0,1\}$, is isomorphic to the
binary De Bruijn graph $B(2,k)$ through the parity word. Its adjacency
matrix satisfies $A^k=J$, the all-ones matrix: **exactly one walk of $k$
ticks joins any two residues**, and $A^\ell=2^{\ell-k}J$ for $\ell\ge k$.
[computed] I confirmed $A^k=J$ at $k=6,9$.

Our low pair graph is the subgraph of $C(k)^2$ in which the bit inserted
at the second tick of every pair is 0 (and the guard removes some edges).
So, ignoring the guard:

* A vertex $y$ is reachable from $x$ in exactly $k/2$ pairs if and only if
  the unique De Bruijn walk from $x$ to $y$ inserts 0 at every odd tick.
  This explains why walks from one vertex stay distinct for $k/2$ pairs.
* For $2N\ge k$ ticks there are $2^{2N-k}$ De Bruijn walks from $x$ to
  $y$, and ours are those whose $N$ odd-tick insertions vanish. If the
  insertions were independent of the endpoints there would be $2^{N-k}$.
  This is the second instance's counting model, now with an exact
  ambient count.

**Correction (15 December 2026, later).** An earlier version of this
section put the question "in one line" as the spread of
$T^{2N}(x+2^kH)\bmod 2^k$ over integers $H$ with zero odd binary digits.
That identification is false: the high part is multiplied by 3 on odd
ticks, so the control bits do not stay in place. [computed]
`claude/machines/switch_syracuse/forced.py` finds it wrong in 232 of 300
walks at $k=6$ and 74 of 300 at $k=40$. The correct form of the
constraint is that the letter appended at the second tick of each pair
equals the parity of $T^k(M)$, where $M$ is the middle residue taken in
$[0,2^k)$. See `switch-syracuse.md`, which also links that letter to
Tao's Syracuse variables.

### 5.2 Is it a known open problem?

**I found no equivalence with a named open problem, and no paper that
treats it.** It belongs to a family whose hard member is Mahler's
3/2 problem, but it sits on the easy side of that family.

* Akiyama, Frougny, Sakarovitch (Israel J. Math. 2008): in base 3/2 every
  digit word of length $k$ is the suffix of the expansion of exactly one
  residue class modulo $3^k$ (Proposition 10). That is the unrestricted
  statement, the analogue of $A^k=J$. Mahler's question, whether some
  $\xi$ keeps $\{\xi(3/2)^n\}$ in $[0,1/2)$ forever, is left open. They
  prove existence for a set of measure $2/3$ of allowed fractional parts
  (Corollary 4).
* Kari and Kopra, *Cellular automata and powers of p/q* (RAIRO 2017,
  arXiv 1710.05737): multiplication by 3/2 is a cellular automaton in
  base 6, the fractional part of $\xi(3/2)^i$ is the time trace of one
  column, and a restriction on fractional parts is a restriction on that
  trace. They prove orbits exist whose trace stays in a set of
  arbitrarily small measure (Corollary 3.11), by counting admissible
  trace words, and that the automaton is strongly mixing for the uniform
  measure (Theorem 4.8).

Our inserted bit is bit $k$ of the current value, which is the time
trace of column $k$ under $T$. "Zero at every odd tick" is a trace
restriction of exactly their kind. Two differences matter.

1. *Entropy.* Mahler keeps half the options per step against expansion
   3/2, so admissible orbits thin out. We keep 2 of 4 extensions per
   pair, so walks multiply by 2 per pair. The counting methods of these
   papers prove existence in such supercritical cases.
2. *What is asked.* They ask for one infinite restricted orbit. We ask
   that a restricted orbit start at a given $k$-bit state and end at
   another. Existence of restricted walks is trivial for us. Hitting a
   target is not addressed there.

So the literature says our restriction is of a mild kind, and gives no
theorem about targets.

### 5.3 Do existing tools prove the equidistribution?

* **Tao**, *Almost all orbits of the Collatz map attain almost bounded
  values* (arXiv 1909.03562). The closest tool. Proposition 1.17 bounds
  the characteristic function of the Syracuse variable
  $2^{-a_1}+3\cdot2^{-a_1-a_2}+\dots$ modulo $3^n$ by $O_A(n^{-A})$, by
  a renewal-process argument. Two obstacles. It is modulo powers of 3
  with random exponents of 2, and ours is modulo powers of 2 with a
  digit-restricted input. And the decay is polynomial in $n$, while
  hitting one residue among $2^k$ needs error below $2^{-k}$, which is
  exponential. Tao remarks that exponential decay is expected and not
  proved. With polynomial decay one gets statements for almost all
  targets, not all.
* **Eberhard and Varjú** (arXiv 2003.08117), after Chung, Diaconis and
  Graham: $X\mapsto 2X+b$ modulo $q$ mixes in $(1.01136\ldots+o(1))
  \log_2 q$ steps for almost all odd $q$, via the entropy of
  Bernoulli-convolution-like measures. Fixed multiplier, odd modulus,
  almost all moduli. Not applicable as stated: our modulus is $2^k$ and
  our multiplier depends on the state. The idea that transfers is the
  reduction of mixing to the entropy of a self-similar measure, which is
  what the Cantor measure on $S$ is.
* **Equidistribution of fractal measures** (Host; Hochman and Shmerkin).
  These push a measure invariant under one base by multiplication in an
  independent base. They give almost-everywhere normality, with no rate,
  for real numbers. I did not read them for this note and cite them
  from memory as the general theory behind the question in 5.1.

### 5.4 Assessment

* The collision question is **not known to be equivalent to an open
  problem**. Its natural statement, equidistribution of the Collatz
  pushforward of a missing-digit Cantor measure at an exponentially fine
  scale, is stronger than what the best current method (Tao's) delivers
  in the neighbouring setting.
* What existing tools plausibly give: **almost all targets** at each
  width, or all targets at a coarser scale ($2^{-c\log k}$ in place of
  $2^{-k}$). Neither yields the theorem at every width, since the
  construction needs the specific targets 0 and a loop.
* What they do suggest: the result is true and of "mixing" type, and the
  right formal object is the De Bruijn frame of 5.1. Any future attempt
  should be written there, where the unrestricted count is exact.
* A realistic provable statement by these methods: for every $k$, the
  number of $x\to y$ walks of $N$ pairs is $2^{N-k}(1+o(1))$ for all but
  a small fraction of pairs $(x,y)$, for $N\ge Ck$. That would be new,
  and it would not finish the construction.
