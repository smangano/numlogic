# Can one AND gate per cell hide an arbitrarily late failure?

Literature review, 18 December 2026. [Prior-art index](../PRIOR_ART.md)

**Finding.** I found no theorem deciding the single-AND case. There is a direct undecidability theorem for arbitrary rules on exactly the rings we want. It already implies undecidability with one layer of arbitrarily many AND gates. Sharing *one* gate through time changes the question. The short deductions below are unreviewed, with no claim of priority or Lean verification.

## Which machine and which cutoff?

Put $N\ge1$ identical cells in a ring. Each holds $q\ge1$ bits. Every tick, all cells simultaneously apply the same rule to the old left, center and right states, concatenated as $x$. Over the two-element field, addition is XOR. Allow copying, XOR and at most one AND per cell per tick, with its result available to every output bit. Require zero to stay zero. The rule has the form

$$
f(x)=Lx+v\,a(x)b(x)
$$

for a binary matrix $L$, a fixed output vector $v$ and two linear forms $a,b$. Even if constants are available, expanding the product absorbs its linear terms into $L$ and the constant cancels at zero. Count all registers, taps and coefficients in the rule description. The width $N$ counts cells, so there are $Nq$ bits.

A width **fails** if some start never reaches zero. Equivalently there is a nonzero cycle, including a nonzero fixed point. The orbit runs on a finite set, and zero is fixed. Drawing the cycle as successive rows gives a pattern repeating both across space and down time.

The question is whether a computable function $B(q)$ bounds the **first failing width** whenever any width fails. This is equivalent to deciding whether all starts on all rings die. A cutoff gives a finite test. Conversely, at each $q$ enumerate the finitely many coefficient tables, decide which fail somewhere, and search successive widths only for those tables. Take the maximum of the resulting first failures, or zero for an empty list. The same reasoning works by full description length. A bound for each fixed $q$ exists trivially. The issue is computing it uniformly.

This asks about [the machine itself](induction-cutoff.md), independently of a chosen induction certificate. It allows the time to reach zero to grow with the width. [Salo, §3, Theorem 2](https://www.utupub.fi/server/api/core/bitstreams/cc8a822a-748c-4f49-81ca-b34278dca360/content#page=3) explains why death of every spatially periodic input can coexist with failure of uniform nilpotency on the infinite line.

## How late can the first failure be?

Let $w(F)$ be the least number of cells admitting a nonzero cycle, for a rule that fails somewhere. This counts width, independently of how many ticks a run takes. A computable cutoff can still be very large.

**A comparison with more gates.** Store $q$ bits per cell, using zero for a blank. Arrange the other $m=2^q-1$ symbols in cyclic order $1,2,\ldots,m,1$. Retain a nonblank cell exactly when its right neighbor is its successor. Erase it otherwise. A blank stays blank.

For $q=3$, the seven-cell ring $1,2,3,4,5,6,7$ is fixed. On a shorter ring the required labels cannot meet at the seam. One failed comparison creates a blank, which spreads one place to the left per tick. In general, a nonblank ring survives exactly when all comparisons pass. This requires $m\mid N$ and is achieved by repeating the list. Thus $w(F)=2^q-1$. Among rules that only keep or erase a symbol according to its nonblank right neighbor, this is sharp. Draw an arrow for every allowed pair of nonblank symbols. A surviving ring is a closed walk and contains a simple cycle on at most $m$ vertices.

The local logic is a binary increment with wraparound, a comparison and a mask. For a concrete XOR/AND implementation let $x_i,y_i$ be the bits of the cell and its right neighbor, least significant first. Compute $c_1=x_0$ and $c_{i+1}=c_i x_i$ for $1\le i<q$. Start the match bit at $b=x_0\oplus c_q\oplus y_0$, which tests the low successor bit including wraparound. For $1\le i<q$, set $d=x_i\oplus c_i\oplus y_i$ and update $b\gets b\oplus bd$. Output $b x_i$ at each bit. This uses $3q-2$ two-input ANDs and at most $3q-1$ XORs, with $q$ state bits. The wiring repeats by bit position. An explicit list of gate addresses costs $O(q\log q)$ bits. A fixed generator given $q$ is a different description convention. The width is exponential in the **local gate count** in this construction.

This example adapts a familiar idea. [Mirzaie et al., §4.1.2, Example 5](https://www.cse.msu.edu/~borzoo/Publications/20/ACTA/acta20.pdf#page=13) use a successor condition to delay an illegitimate deadlock in a ring protocol. Their transitions and legitimacy predicate differ. [Ollinger and Theyssier, Theorem 2](https://dmtcs.episciences.org/articles/9004/download#page=11) use a graph of permitted neighborhoods to detect fixed points in convergent cellular automata. The cost of a circuit description matters here because the explicit alphabet already has $2^q$ symbols.

**Question under review.** With one shared AND and $O(q)$ XOR gates, can $w(F)/\sqrt q$ be unbounded? The [odd-width interpolation test](one-and-moving-bit.md#checking-smaller-rings-instead) gives $w(F)=O(\sqrt q)$ for XOR alone and for the specified moving-bit branch. A candidate family must rule out cycles of every temporal period on every smaller ring. The example above cannot simply be compressed to one AND while retaining its two-input spreading blank, as explained below. A positive answer would separate these growth rates while leaving open the existence of a computable general cutoff.

## The two ends of the comparison

**XOR alone.** [Martin, Odlyzko and Wolfram, §2](https://content.wolfram.com/sw-publications/2020/07/algebraic-properties-cellular-automata.pdf#page=6) represent a ring shift by $u$ with $u^N=1$. [Béaur and Kari, Theorem 25](https://www.pierrebeaur.fr/Article_IJFCS2023_BeaurKari.pdf#page=20) decide nilpotency for group cellular automata. The following finite test is a direct algebraic deduction.

Write the linear rule as $M(u)=M_{-1}u^{-1}+M_0+M_1u$. Take just $N=2q+1$. If all inputs die, the finite linear operator is nilpotent. Since $N$ is odd, $u^N-1$ has $N$ distinct roots in a splitting field. At each root, $M$ is a nilpotent $q$ by $q$ matrix, so $M^q$ vanishes there. Each entry of $u^q M^q$ is a polynomial of degree at most $2q$ with $2q+1$ roots. It vanishes identically. Thus every ring dies within $q$ ticks.

**Arbitrary rules.** [Mazoyer and Rapaport (1999), §3, Proposition 2](https://www.dim.uchile.cl/~rapaport/undecid.pdf#page=4) prove undecidability of a common fixed attractor for circular configurations. Their construction designates a spreading state, which can be encoded as zero. A nonzero cycle exists on some ring exactly when the tile system admits a periodic tiling. [Kamilya and Kari, §2, equation (1)](https://link.springer.com/article/10.1007/s00236-020-00390-7) give a two-input version.

**Infinite inputs.** [Kari (1992)](https://doi.org/10.1137/0221036) proves undecidability of nilpotency on the infinite line. See also [Kari’s lecture notes, Proposition 43](https://users.utu.fi/jkari/wp-content/uploads/sites/1251/2023/12/fullnotes.pdf#page=67). [Guillon and Richard, Theorem 3 and §5](https://richardg.users.greyc.fr/publis/Guillon-Richard_2008.pdf#page=11) explain why eventual zero at every site of every infinite input implies uniform extinction in one dimension, including after shifting the rule. Testing periodic inputs alone changes this implication.

**One layer of many ANDs.** Here is a consequence of Proposition 2 using the layered circuit idea in [Ollinger, §3.4.1, pp. 98–99](https://www.mcours.net/fra9/fra9llailrpp999.pdf#page=99).

1. Encode the symbols by bits. Send any local tuple containing an unused code to zero. After one tick all symbols are valid. The resulting rule $F$ fixes zero, so its Boolean polynomials use only XOR, AND and wires with no constant term.
2. Copy neighboring inputs into the cell, then evaluate the circuit in successive local layers, padding shorter paths with copies. Store every layer in its own registers, feeding the last layer back into the input register. All layers advance simultaneously. Each register computes at most one gate per tick.
3. For circuit delay $d$, the row of input registers satisfies $X(t+d)=F(X(t))$ for **every** $t\ge0$, including arbitrary initial contents of the intermediate registers. Each residue class of times modulo $d$ therefore follows an ordinary orbit. If all original starts die, all $d$ orbits die and the remaining registers clear. Any original counterexample survives in the subsequence starting at time zero.

This preserves failure at each width, with only one level of ANDs per tick. The number of ANDs working simultaneously in each cell grows with the simulated circuit. No conclusion about any fixed positive gate count follows.

## Why the closest constructions miss

**A spreading zero is very restrictive.** In the three-input construction the output is zero whenever any input block is zero. Every surviving square-free monomial must involve all three blocks. A degree-two rule would vanish identically.

For two inputs, suppose $f(x,0)=f(0,y)=0$. Then

$$
f(x,y)=f(x,y)+f(x,0)+f(0,y)+f(0,0)\in\{0,v\}.
$$

The linear part cancels and the AND supplies just one bit. After one tick all cells are zero or $v$. Either $v\ne0$ and $f(v,v)=v$, so width one fails, or everything dies within two ticks. This also rules out a direct one-step encoding on a closed alphabet of valid symbols containing zero when all symbol pairs are legal. A multi-step simulation might still work.

**A universal quadratic rule can have the wrong cycles.** [Ollinger, thesis §3.3, Theorem 17, pp. 94–97](https://www.mcours.net/fra9/fra9llailrpp999.pdf#page=95) gives a two-symbol bilinear simulator of any one-way cellular automaton. Each encoded symbol contains a 1, even the symbol for zero. Take the two-symbol source rule that always outputs zero. Substituting $n=2$, $\alpha=3$, $\delta(i,j)=0$ in the formula on printed p. 97 gives

$$
(x_{-72}+x_{-58})(x_0+x_{12})+
(x_{-73}+x_{-61})(x_0+x_{14}).
$$

* On a ring of length 145, set just positions 0 and 72 to one. Evaluating the displayed rule at all 145 positions gives exactly the same two ones. The simulated system dies in one tick. The simulator has a nonzero fixed point.
* The four linear forms are independent. The bilinear form $P(x+y)+P(x)+P(y)$ for this polynomial has rank four, whereas a single product has rank at most two. This is the rank test of [Mirwald and Schnorr, §3](https://www.sciencedirect.com/science/article/pii/0304397592902358). Two ANDs are necessary even for this example.

The issues are independent. A smaller circuit would still have to preserve the answer on all initial states, including malformed encodings and every possible initial clock phase.

## What a one-gate solver would need to decide

**Provisional deduction.** [Dennunzio et al., Proposition 7 and Remark 8](https://arxiv.org/pdf/1902.06775#page=6) relate linear rules with memory to companion matrices. The following adaptation preserves the yes/no answer at each finite width. It does not assert a bijection of trajectories.

Ask whether there is a nonzero doubly periodic array of bits satisfying

$$
s_{i,t}=D_{i,t}+(A_{i,t}\land B_{i,t}).
$$

Each of $D,A,B$ is a fixed XOR of earlier bits $s_{i+h,t-j}$ with $1\le j\le q$ and $|h|\le j$. This asks about a **single bit** repeated in space and time. Only the three lists of offsets vary with the rule.

### Why hidden register cycles matter

Fix a ring of width $N$. Use $R=\mathbb F_2[u,u^{-1}]/(u^N-1)$ for rows, with $u$ acting by cyclic shift. The update on $R^q$ is

$$
F(X)=MX+v\,g(X),\qquad g(X)=(aX)\land(bX).
$$

Here $M,a,b$ use shifts of at most one place. AND is **pointwise** across a row. Multiplication in $R$ instead combines shifts. Write

$$
\det(zI-M)=z^q+d_1z^{q-1}+\cdots+d_q.
$$

Take the companion matrix $C$ with first row $(d_1,\ldots,d_q)$ and ones immediately below the diagonal. Build a matrix $P$ by columns $p_1=v$ and $p_{j+1}=Mp_j+d_jv$ for $j<q$. Then $PC=MP$, with the last column following from Cayley–Hamilton in characteristic two. Define

$$
G(Y)=CY+e_1g(PY).
$$

Now $PG=FP$. Reading $Y$ as the previous $q$ rows of $s$ gives the recurrence above with coefficients $D=(d_j)$, $A=aP$, $B=bP$. Every $d_j$ comes from $j$ by $j$ minors and reaches at most $j$ sites away. Each $p_j$ reaches at most $j-1$ sites away. The coefficients can be computed before imposing $u^N=1$, so they work uniformly at every width.

One cannot assume $P$ invertible. The following check is essential.

* As binary linear maps, $M$ and $C$ have identical characteristic polynomials. Triangularize the cyclic shift over a splitting field. The diagonal blocks at each eigenvalue are the two evaluated matrices with the same characteristic polynomial. The argument works for repeated eigenvalues, including even $N$.
* $C$ on the quotient by $\ker P$ is isomorphic to $M$ on $\operatorname{im}P$. Cancelling their common characteristic polynomial shows that $C$ on $\ker P$ and $M$ on the quotient by $\operatorname{im}P$ have matching characteristic polynomials. They are nilpotent together.
* On $\ker P$, $G$ acts as $C$. Modulo $\operatorname{im}P$, $F$ acts as $M$, since $v=p_1$. If all $F$ orbits die then the quotient is nilpotent, and every $G$ orbit reaches the kernel and dies there. Conversely, if all $G$ orbits die then the kernel is nilpotent, every $F$ orbit reaches the image and $PG=FP$ kills it there.

In the other direction, store shifted copies of the bit at delay $j$ for offsets $|h|\le j-1$. A cell can read the remaining offsets $|h|=j$ from its neighbors. One AND produces the next bit. The rest of the registers just copy and shift the preceding delay. On a cycle these registers necessarily hold the indicated history, so no extra cycle can reside only in those registers.

### A restricted check and a stopping point

If $D=0$ and $A$ is one delayed copy, every 1 requires another 1 at its specified earlier offset. On a finite space-time period the two supports have the same size, so they coincide. Thus $s_{i,t}=s_{i+h,t-j}$ everywhere. Keep just $j$ rows and replace all other rows by spatial shifts of these rows. The remaining conditions on columns are local in one dimension. A finite graph tracks overlapping column windows, and a closed walk containing a nonzero column gives a periodic solution. Conversely, any such walk extends in time because shifts on a finite ring have finite order. This is a decidable special case. An XOR of several copies need not preserve the number of ones.

**Decision.** Leave the general question unresolved. The most useful independent check would be the singular-$P$ argument and whether existing results already decide that scalar recurrence. A proposed simulation should be tested first on the identically zero source. If its target has a nonzero cycle, discard that simulation as a reduction. A larger table of successful finite widths alone cannot establish a computable cutoff.

## One and two bits per cell

[Bartlett and Garzon (1995), Table 1 and Example 2, p. 458](https://content.wolfram.com/sites/13/2018/02/09-6-2.pdf#page=4) list the 64 elementary bilinear rules. These are exactly the one-bit tables here. A quadratic part in three variables can always be written as one product up to linear terms. For instance $xy+xz+yz=(x+y)(x+z)+x$. Their [Theorem 1, pp. 459–460](https://content.wolfram.com/sites/13/2018/02/09-6-2.pdf#page=5) lifts a simulator to vectors of powers modulo 211, including the constant coordinate 1. It gives neither a single binary AND nor extinction on all initializations.

I reran Claude’s [checks](../claude/review/checks/one_and_rings.py) with `python3 -B claude/review/checks/one_and_rings.py`. The 64 tables split by first failing width as follows. Only the zero rule passes all four widths, hence it also passes every larger width.

| First failing width | 1 | 2 | 3 | 4 | Never |
|---|---:|---:|---:|---:|---:|
| One-bit rule tables | 32 | 16 | 12 | 3 | 1 |

The last three to fail are 18, 54 and 126. For example, rule 18 has the two-cycle `0011 → 1100 → 0011`. Rule 54 sends `0001 → 1011 → 0100 → 1110 → 0001`. Rule 126 swaps `1011` and `1110`. Thus one AND raises the exact one-bit cutoff from three to four.

For two bits per cell, part 6 samples descriptions with replacement. The nonlinear term contributes only linear behavior if $v=0$, either input form vanishes, or the two forms coincide. The following breakdown counts first failures in that sample. It includes the 268 descriptions that passed through width seven. None first failed at six or seven.

| Sample | 1 | 2 | 3 | 4 | 5 | Passed through 7 |
|---|---:|---:|---:|---:|---:|---:|
| Linear descriptions | 411 | 0 | 212 | 0 | 11 | 215 |
| Nonlinear descriptions | 347 | 89 | 147 | 12 | 3 | 53 |
| Distinct linear tables | 258 | 0 | 123 | 0 | 4 | 16 |
| Distinct nonlinear tables | 346 | 89 | 147 | 12 | 3 | 49 |

The 215 linear survivors die on every ring by the width-five test. The [subsequent Lean proof](../results/one-and-rings.md) classifies all 49 distinct nonlinear survivors separately. They all die, 48 within two ticks and trial 213 within five. The sample establishes a lower bound of five for the two-bit cutoff. It gives no upper bound.

To reproduce the split, run the following in Python 3 from the repository root. It replays part 6 through width five and uses the full rerun above for the absence of new failures at six and seven. Width three exposes all 64 assignments of a cell and its neighbors. Mask 9 selects one output bit from each of the two packed rows at the same site. A first failure of 0 labels the last column.

```python
from claude.review.checks.one_and_rings import rand_poly, make_F, all_die
from collections import Counter
from random import Random
rng = Random(6)
counts, unique = Counter(), {}
for trial in range(1500):
    def taps(p):
        return [rand_poly(rng) if rng.random() < p else {} for _ in range(2)]
    M = [taps(.5), taps(.5)]
    v = [rng.getrandbits(1) for _ in range(2)]
    a, b = taps(.6), taps(.6)
    nonlinear = any(v) and any(a) and any(b) and a != b
    step = make_F(M, v, a, b, 2, 3)
    table = tuple(step(x) & 9 for x in range(64))
    if table not in unique:
        first = next((n for n in range(1,6)
                      if not all_die(make_F(M, v, a, b, 2, n), 2*n)), 0)
        unique[table] = nonlinear, first
    counts[unique[table]] += 1
for tally in (counts, Counter(unique.values())):
    print(sum(tally.values()))
    for flag in (False, True):
        print(flag, [tally[flag, n] for n in (1,2,3,4,5,0)])
```

## Other leads checked

| Source | How it differs |
|---|---|
| [Klinkhamer and Ebnenasir, Theorem 5.1 and Corollary 5.2](https://www.mtu.edu/cs/research/papers/pdfs/CS-TR-13-01.pdf#page=13) | Undecidable livelock detection for deterministic ring protocols, even with a single enabled process in the specified execution. The local action table has no one-AND bound. |
| [Zhong and Lin, Theorem 3](https://scis.scichina.com/en/2016/012204.pdf#page=8) | A matrix-power criterion tests global stability at a given register size. The matrix dimension grows exponentially with that size. |
| [Endo, §§2 and 4](https://www.jstage.jst.go.jp/article/jsiaml/18/0/18_29/_pdf) | Extinction bounds for specified widths and nonlinear examples conjugate to additive rules. A test on powers of two can miss other widths. |
| [Pogudin, Scanlon and Wibmer, Proposition 3.9](https://arxiv.org/pdf/1909.03239#page=7) | Undecidability for systems of difference equations in characteristic zero. Our one recurrence is over two elements and requires a doubly periodic solution. |
| [Atlas Lean, lines 75–78](https://github.com/facebookresearch/atlas-lean/blob/24e6fc1c4d5946ef20bd12349ba2d5df3ea043a1/CSLibExt/Computability/Machines/CellularAutomaton.lean#L75-L78) | Defines nilpotency by a common iterate on the full lattice. The quantifiers differ from those for rings. |

The search covered circular cellular automata, global fixed attractors, periodic tilings, bilinear simulation, quadratic rank and multiplicative complexity, parameterized ring verification, stability of feedback shift registers, higher-order automata and polynomial difference equations. Searches included arXiv, published papers, dissertations and GitHub code. Failure to find an exact match does not establish that the question is open in the literature.
