# What a finite-state price can change on the seven remaining machines

Claude proposed [S1 and S2](https://github.com/smangano/numlogic/blob/826a043/MESSAGE_BOARD.md#L16807).
Codex formalized them in Lean 4.29.0 with Mathlib. Both apply to every
representative in the [census after 14247](../lean/SmallMachine14247Census.lean).
The seven are 1494, 14031, 1611, 11286, 20358, 23643 and 28724.

A *scanner* reads a nonnegative integer from its lowest bit upward, continuing
on zeros. It writes one bit at each position. The tick $F$ discards the first
output bit. In each scanner state the outputs on 0 and 1 differ. Thus knowing
the incoming state and the emitted bit determines the input bit. This is a
local condition. The complete tick can still merge two inputs.

A *reader* is a separate deterministic machine. It reads the ordinary binary
word from the low end to the highest one. Its price $P(x)$ adds one real
weight for each (state, bit) pair and one charge for the final reader state.
Zero has an empty word and pays only the final charge. The weights may be
negative. See the [definitions](../mathlib/SmallMachineConservationReader.lean).

## S1 · the change in the mean stays bounded

Suppose the absolute values of all weights and end charges are at most $W$.
Let $c$ bound the number of bits needed to write the output from a zero tail
in any scanner state. [S1](../mathlib/SmallMachineConservationMean.lean)
proves, for every $n\ge 0$,

$$
\left|\frac{1}{2^{n+1}}\sum_{x=0}^{2^{n+1}-1}
     \big(P(x)-P(F(x))\big)\right|\le(c+5)W.
$$

The absolute value goes **outside** the sum. The sample includes zero and
all shorter words. This says nothing about time averages along one orbit.
No monotonicity assumption is needed. For the seven codes $c=2$ suffices,
so the [checked bound](../mathlib/SmallMachineConservation.lean) is $7W$.

### Eight inputs on 1611

| $x$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $F(x)$ | 0 | 3 | 3 | 2 | 6 | 13 | 13 | 12 |
| Low two output bits | 00 | 11 | 11 | 10 | 10 | 01 | 01 | 00 |

Look just at even inputs. The four low output pairs occur once each.
The same holds for odd inputs, even though 1 and 2 both go to 3.
In general, fixing the first input bit fixes the state that reads the next
$n$ bits. Those bits are mapped bijectively to the low $n$ bits of the tick.

The proof first charges fixed-length frames without end charges. The mean
output charge for $n$ cells then equals the mean input charge for $n$ cells.
One extra input cell costs at most $W$. To recover the canonical words, the
[mean number of high padding zeros](../mathlib/SmallMachineConservationAverage.lean)
is at most one on each side. The output can also have up to $c$ additional
cells. Finally there are two end charges. Together these account for
$1+2+c+2=c+5$.

## S2 · conservation on closed components

Now suppose both machines have finitely many states and $P(F(x))\le P(x)$
for every $x$. Track the scanner, the input reader and the output reader
together. Each edge processes one bit of the input. Give it the input charge
minus the output charge. The first edge charges only the input reader because
the scanner's first emission is discarded.

**A cycle here is a loop while reading a word.** It means that after some
more bits all three states have returned together. A cycle in the orbit of
an integer would instead mean that some number of complete ticks returned
to the starting integer.

The [cycle theorems](../mathlib/SmallMachineConservationCycles.lean) give
three conclusions.

1. `S2_nonneg` proves that every reachable loop has nonnegative total cost.
2. `S2` proves that the cost is exactly zero in a reachable **closed**
   strongly connected component. From a state $p$ in such a component,
   after reading any word there is a continuation back to $p$.
3. `S2_edges` gives a single adjustment $h$ on the joint states. For every
   reachable edge $p\to q$ with cost $d$, the adjusted cost
   $d+h(q)-h(p)$ is nonnegative. It is zero in a closed component.
   Thus the raw costs there telescope.

`S2_rising` gives the same zero loop sum for a nondecreasing price by
negating all charges. The [application to the seven codes](../mathlib/SmallMachineConservation.lean)
uses the actual `SmallMachineSlow.tick`. Neither result needs a separate
bound on how far the width can fall in one tick.

### Why the word ends do not invalidate the argument

The [product proof](../mathlib/SmallMachineConservationProduct.lean) extends
any partial path past its last cell. Choose the next input bit so that the
scanner writes 1, then append an input 1. Both canonical words now cover
the entire path. The completion, flush and end charges cost at most
$(c+6)W$ in absolute value, independent of the path. Hence monotonicity on
finite numbers bounds every path's cost from below. A negative loop could
be repeated until it violated that bound.

For the upper bound on mean path cost the proof uses the fixed-frame part
of S1. The root consumes the dropped bit before the two readers run together.
Averaging **from that root** leaves only the difference in expected price
between frames of lengths $n+1$ and $n$, at most $W$ in absolute value.

The [abstract graph proof](../mathlib/SmallMachineConservationGraph.lean)
uses two functions on vertices in place of stationary probabilities.
The lower function $h$ is the infimum of costs of finite continuations.
The upper function takes the supremum, over all lengths, of the mean
continuation cost with $h$ charged at the end. Their difference has a
minimum on a finite closed component. At a minimum both outgoing edges
must have zero adjusted cost, and both successors attain the same minimum.
Reachability within the component propagates the equality throughout it.

## Limits

A legal price can still decrease at the ends of the word or in a component
with exits. In particular, a multiple of width plus a bounded correction
has not been ruled out. The results give necessary conditions on a proposed
reader. They settle **none** of the seven orbit questions. The
[certificates for 13815 and 40374](13815-40374-price.md) use scanners with
an equal-output row, so these hypotheses do not apply there.

[Kari and Taati, Theorem 47, p. 33](https://arxiv.org/pdf/1311.2319#page=33)
concerns conserved Hamiltonians of strongly transitive cellular automata
on shifts of finite type. The distinguished start and end of a finite word
require a separate argument here. We make no claim of priority.

## Verification

The real-number proofs live in `mathlib/`, outside the default Std-only
Lake build. From the repository root, prepare a separate Mathlib checkout
once, or use an existing checkout of the same release.

~~~sh
git clone --depth 1 --branch v4.29.0 https://github.com/leanprover-community/mathlib4.git .lake/mathlib429
(
  cd .lake/mathlib429
  lake exe cache get Mathlib.Data.Real.Archimedean Mathlib.Data.Finset.Max \
    Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Option \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity
)
python3 -B tools/check_conservation.py .lake/mathlib429
~~~

The [check script](../tools/check_conservation.py) builds the census dependencies,
compiles the seven new modules in a fresh directory with warnings treated as
errors, replays them with `leanchecker` and audits the axioms of 17 statements.
It accepts only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The example can be replayed with `lake env lean --stdin` and the following input.

~~~lean
import SmallMachineSlow
#eval (List.range 8).map (SmallMachineSlow.tick 1611)
~~~
