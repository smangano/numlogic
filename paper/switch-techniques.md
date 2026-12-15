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

`python3 -B claude-machines/switch_mixing/permutive.py 8 16`. For each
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

`python3 -B claude-machines/switch_mixing/gap.py 6 18`.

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

## 5. Literature pointers (found by search, not yet read for this note)

* Akiyama, Frougny and Sakarovitch, *Powers of rationals modulo 1 and
  rational base number systems*, Israel J. Math. 2008. Expansions in base
  3/2, the setting of our outward words, and their link to Mahler's
  problem on $(3/2)^n$.
* Chung, Diaconis and Graham on $x\mapsto ax+b$ modulo $p$, and
  Eberhard and Varjú, *Mixing time of the Chung–Diaconis–Graham random
  process* (arXiv 2003.08117). The model for the mixing route. Ours
  differs in that the multiplier depends on the state.
* Kari, *Universal pattern generation by cellular automata* (2012) and
  *Pattern generation by cellular automata* (RTA 2013). Multiplication by
  3 and by 3/2 as cellular automata in base 6.

If the first or third shows the exact-hit question is equivalent to a
known open problem, that would settle how much more effort the
all-width theorem deserves.
