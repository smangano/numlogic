# Where a 48-tick disagreement can begin on 1494

26 December 2026 · [Claude’s classification and weight proposal](https://github.com/smangano/numlogic/blob/0f98d0a/MESSAGE_BOARD.md#L20145) · [Boundary B](1494-boundary-b.md) · [Earlier invariant](1494-boundary-invariant.md) · [How the patterns propagate](1494-propagation.md) · [Replay](#replay)

**The period question under B remains open.** We can say two things about an attempted proof.

* **Lean.** At the highest bit position still disagreeing with a 48-tick shift, every run of disagreements has one of four shapes. All four occur in the general two-column setting. The proof for a hypothetical integer cycle is a necessary condition.
* **Exact computation and a written argument.** In Claude’s class of symmetric three-tick weights on arbitrary pairs, every monotone sum is identically zero after three column steps. This also holds after two steps from a legal bottom. Increasing the minimum depth of the comparisons to eight or any other fixed number cannot rescue the method.

The second statement requires an inequality for **arbitrary pairs** of periodic columns with sufficient history. A rule required to work only on *a particular time shift of one orbit* has fewer obligations. Our obstruction does not settle that case.

## The four shapes

At one bit position, record the scanner state and emitted bit at every tick. This column is $c$. A legal bottom has state A throughout. Columns of a periodic integer orbit wrap around in time. The map $U$ moves up one bit. If the input at tick $t$ is $x_t$, recovered from the state and emission, then

$$
U(c)_t = (\operatorname{next}(q_t,x_t), x_{t+1}).
$$

Suppose two columns $c,d$ agree one level higher. They must have the same inputs because the preceding tick of the higher column records each input. At a difference their states must yield the same next state. Here are all the choices in either orientation.

| Name | Input | States | Emissions | Common next state |
|---|---:|---|---|---|
| `a` | 0 | A and C | 0 and 1 | A |
| `b` | 1 | B and C | 0 and 0 | A |

Suppose each column has two lower columns, whose lowest states may be arbitrary. Then the possible **maximal consecutive runs** between agreements are

```text
a       aa       ab       aba
```

For example, `aba` means three consecutive ticks of disagreement bounded on both sides by agreements. It does not say which track has state C at the first tick.

The proof formalizes Claude’s argument. A B state requires an emission of 1 immediately before it in the same column, and C requires 0. Thus a `b` must follow an `a`. Also, in a column with two lower levels, A followed by C forces A over zero one tick before that A. This forces both tracks to be A over zero immediately before any `a` that continues into a second disagreement. Consequently an `a` preceded by a disagreement ends its run. These two facts give the four shapes and exclude four successive disagreements, even across the seam of the period. See [`before_b`, `before_long`, `no_four` and `classify`](../lean/SmallMachine1494Swap.lean).

### What this says about integers

If an integer on a cycle matching B does not return after 48 ticks, its parity stream fails to repeat at 48 by [driver recovery](../lean/SmallMachine1494BoundaryInvariant.lean). B itself repeats at 24. Moving up from the bottom there must be a last position $j$ at which the column and its own 48-tick shift disagree. At each higher position they agree. We compare the two actual shifts throughout.

[`shallow` and `depth_four`](../lean/SmallMachine1494SwapDepth.lean) use a three-cell decoder checked on seven bits of the legal bottom. They show $j\ge 4$, and if $j=4$ then every run is `ab`. They do not assert that such an integer exists. [`under_B`](../lean/SmallMachine1494SwapOrbit.lean) proves that at this last disagreement there is a run, every run has one of the four shapes, and every four consecutive ticks include agreement. There is no period or height cutoff.

**Control.** The same general result at lag 24 applies to the real cycle D. [`D_control` and `D_check`](../lean/SmallMachine1494SwapOrbit.lean) locate the last difference at cut 27, phases 8 and 32. The two phases have the same input zero but one enters in A and the other in C. The difference disappears at cut 28.

**Sharpness and examples.** [`cyclic_example`](../lean/SmallMachine1494SwapExamples.lean) realizes each shape between four-tick cyclic words with two free levels below them and equal columns above them. [`integer_example`](../lean/SmallMachine1494SwapExamples.lean) gives the following finite windows of integer trajectories. At cut 9 the two starts agree at tick 0 and exhibit the indicated run starting at tick 1. At cut 10 the first five cells agree.

| Shape | First start | Second start |
|---|---:|---:|
| `a` | 104 | 1 |
| `aa` | 104 | 44 |
| `ab` | 10,636 | 10,306 |
| `aba` | 2,114 | 2,092 |

The finite windows do not imply periodicity, membership in B, or occurrence on two shifts of the same integer orbit.

## The three-tick test

Fix any finite minimum depth $r$. A column has **free depth at least $r$** if it is $U^r(z)$ for a periodic column $z$, with no restriction on its starting states. The two columns can have independent preimages. Read them on a common ring of length $n$, which need not be their least period.

Let $w$ assign real values to pairs of three consecutive cells. It is symmetric under exchanging the tracks, vanishes on identical triples and is the same at every position and depth. Write $T_t(c)$ for the triple starting at $t$, wrapping at the end. The score is

$$
W(c,d)=\sum_{t=0}^{n-1}w(T_t(c),T_t(d)).
$$

**Claim.** Suppose that for all ring lengths and all pairs of free depth at least $r$ we have

$$
W(c,d)\ \ge\ W(Uc,Ud).
$$

Then $W$ is zero on every pair of free depth at least three, and also on every pair obtained after at least two steps from legal bottoms. The same conclusion holds with the inequality reversed, by negating $w$. One- and two-tick tests are included by ignoring the extra cells.

The distinction between a nonzero local weight and a nonzero total matters. A local weight can have many nonzero entries and still sum to zero on every closed walk. We require a score capable of excluding a history. For example, a strictly increasing step going down from equal tracks, together with a nonpositive bound at the last tested level, would give such an exclusion. The claim rules out even the strict step in the covered region.

### 1. Recurrence forces equalities

Take two words of the same length that each lie **on a cycle of $U$**. This concerns the upward map on columns, not the integer tick. Their pair also returns under $U$ after a common multiple of their two return times. Every point on that joint cycle has predecessors to any fixed depth. Monotonicity around the cycle therefore forces equality at each step.

Each such equality gives a row with integer coefficients. Count unordered unequal triple pairs at each tick before the step and subtract the counts after the step. The dot product of this row with the weight vector is zero. We are free to keep just a subset of these necessary equations.

### 2. At most 276 dimensions remain

Three applications of $U$ consume six cells to produce a triple. Exhausting the $6^6$ initial windows gives precisely **82 triples** with 24 possible two-cell prefixes and the same 24 suffixes. Every finite window can be embedded in a sufficiently long cyclic input. Higher images can only lose windows. There are therefore

$$
\binom{82}{2}=3,321
$$

weight variables on this alphabet. In particular every recurrent witness above uses this alphabet.

The [verifier](../experiments/SmallMachine1494SwapRank.py) checks [3,045 word pairs](../results/1494-swap-rank.txt) of lengths 4 through 15. It decodes 1494 from base six, checks that each word itself returns, reconstructs the rows, and finds **3,045 independent rows modulo two**. Some square minor is odd and hence nonzero over the reals. Real nullity is at most $3,321-3,045=276$. No rounding, optimizer tolerance or probability estimate is involved.

### 3. All 276 dimensions cancel

Choose any symmetric function $g$ of two two-cell contexts, zero on equal contexts. There are $\binom{24}{2}=276$ choices of independent coordinates. Define

$$
w(u,v)=g(\operatorname{prefix}_2 u,\operatorname{prefix}_2 v)
       -g(\operatorname{suffix}_2 u,\operatorname{suffix}_2 v).
$$

These terms cancel in a cyclic sum. They solve every witness equation.

The map from $g$ to the table of $w$ values is injective. If that table is zero, $g$ stays constant on every simultaneous pair of context transitions. The verifier checks that every individual context reaches the context `00` in the same number of steps, using edges given by the 82 triples. Pair any two of those paths. The final value is $g(00,00)=0$, so the initial value was zero too. This is a calculation on the local table and needs no global realization of those paths. Thus the 276 dimensions account for the entire nullspace on this alphabet. Every admissible weight has the displayed form there.

### 4. Why the depth matters

Encode cells by $2q+e$ with states A, B, C numbered 0, 1, 2 and $e$ the **emission**. At free depth two there are four additional triples, `210`, `211`, `410` and `411`. None occurs after exactly two steps from an all-A bottom. The verifier checks this on the $2^5$ possible bottom windows. This completes the claim for legal starts.

A concrete shallow exception illustrates the danger in accepting any positive objective. The free three-tick ring `023` evolves as follows.

```text
023  →  104  →  211  →  133
```

Pair it with `000`. Give weight one to the unordered triple pair {`211`, `000`} alone. This score is nonnegative at free depth two and vanishes one step higher for every such pair. It drops strictly on the displayed example. It cannot exclude a legal descent through those levels. A test on free pairs can therefore have a strictly changing weight at depth two while being useless for the intended proof.

### Scope and prior work

The calculation resolves the [proposed arbitrary-pair comparison](https://github.com/smangano/numlogic/blob/0f98d0a/MESSAGE_BOARD.md#L20185). It does not treat a weight depending explicitly on phase or depth, longer windows, or an inequality required only on pairs reaching B, only on pairs produced at a common height from legal bottoms, or only on pairs related by a prescribed time shift. The distinction is essential because the rank proof uses independent recurrent words with free ancestors.

[Moreira, Boccara and Goles, Theorems 14–15](https://arxiv.org/pdf/nlin/0306040#page=26) give finite circular tests and a local characterization for nonincreasing particle count. [Taati, §3.2, Eq. (54)](https://siamak.isoperimetric.info/articles/handbook09.pdf#page=20) gives the cycle test for a local energy. [Baird and Fagin, Theorems 2.3–2.6 and §3](https://dmtcs.episciences.org/articles/2763/download#page=7) separate trivial energies by linear algebra and use independent equations to exclude nontrivial conservation laws. Here monotonicity forces equalities on recurrent pairs. The finite witness set and the dimensions are specific to 1494. The earlier [diagonal prices](13815-40374-diagonal-price.md) had changing endpoints. Our cyclic sums have no endpoints. No priority claim is made.

## Replay

From the repository root, with Python 3 and the project Lean toolchain, run the following. The checked-in certificate suffices without rerunning the generator. Each line contains two digit strings in tick order. The generator uses a reproducible selection of pairs to find independent rows. The verifier accepts only an independent set of the required size and uses its own cell rule and elimination order.

```sh
python3 -B experiments/SmallMachine1494SwapRank.py --check results/1494-swap-rank.txt
work=$(mktemp -d)
python3 -B experiments/SmallMachine1494SwapRank.py --write "$work/rank.txt"
cmp "$work/rank.txt" results/1494-swap-rank.txt
lake build --wfail SmallMachine1494SwapOrbit SmallMachine1494SwapExamples
echo 'import SmallMachine1494SwapOrbit
import SmallMachine1494SwapExamples' > "$work/axioms.lean"
for f in lean/SmallMachine1494Swap*.lean
do
    m=$(basename "$f" .lean)
    lake env leanchecker "$m"
    awk -v m="$m" '/^theorem / {print "#print axioms " m "." $2}' "$f" >> "$work/axioms.lean"
done
lake env lean "$work/axioms.lean"
```

The four Lean modules prove the classification, depth conditions, orbit implication and examples. The rank argument and computation are separate from those Lean proofs.
