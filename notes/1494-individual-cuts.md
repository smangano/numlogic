# What must one path remember?

[Controlled 1494](1494-free-bit.md) · [Reader definitions](1494-symbolic-depth.md) · [Earlier common cuts](1494-compulsory-cuts.md) · [Replay](#replay)

**Five live colors are necessary on every qualifying path, and one path attains five.** Lean proves this for every integer height $32 \le H \le 7471$ and every lift depth $4 \le d \le 6$. The result counts colors needed to keep incompatible cuts apart. How many states an actual deterministic reader needs is a further question.

## Changing the order of the choices

Start with a genuine path of the controlled machine from high row zero. Require it to reach a row at least $H$ and admit $d$ successive lifts with both boundary bits free. Write $w$ for its word of labels. Each label records the parity of the current row and the control choice.

The [previous test](1494-compulsory-cuts.md) chose one collection of cuts that occurs on **every** qualifying path. The new test lets us inspect the path **before** choosing its cuts. Put an edge between cuts $i$ and $j$ if either crossing fails the depth-$d$ lift test. For example, if $i<j$ and the word is $ABC$ with cuts just before and after $B$, the two crossings are $AC$ and $ABBC$. A deterministic reader in the same state at both cuts can delete or repeat $B$ while retaining acceptance. If either crossing fails, these positions require different live states.

Write $G_d(w)$ for this graph and $\chi$ for the smallest number of colors that keep adjacent vertices distinct. The quantity at issue is

$$
\min_{w\ \mathrm{qualifying}} \chi(G_d(w)).
$$

A lower bound on this minimum has to hold no matter which path the reader accepts. A large graph for a sample pooled across many paths answers a different question.

The [whole-word split lemma](../lean/SmallMachine1494SymbolicPathWitness.lean) shows why checking only the $|w|+1$ positions is sufficient. Extend a cut of a shorter factor to its position in $w$. Each short crossing is a contiguous segment of the corresponding long one. A lift of the long crossing restricts to a lift of that segment. Hence a coloring on all positions works on all cuts of all factors, even with repeated occurrences. Conversely the complete word is itself a factor.

## Two first arrivals differing in five labels

The two examples are the first and eighth paths already used in the [eleven-word avoidance proof](../lean/SmallMachine1494SymbolicCeiling.lean). Both first cross 4,096 at tick 43. Their first 32 labels are identical. Each word admits six lifts.

~~~text
             first 32 labels                   last 11
row 7464     12332321020230302120023300210002  22002122022
row 7471     12332321020230302120023300210002  30002130023
~~~

| Endpoint | Clique witnessing the lower bound, indexed from cut 0 | Colors required at depth 6 | Ordered same-color pairs checked |
|---:|---|---:|---:|
| 7,464 | 3, 29, 30, 31, 37, 42 | 6 | 404 |
| 7,471 | 0, 9, 12, 33, 36 | 5 | 400 |

[Lean verifies both color counts](../lean/SmallMachine1494SymbolicContrast.lean). The arithmetic replay checks the displayed cliques. For the five-color lower bound Lean uses the older [seven cuts](../lean/SmallMachine1494SymbolicSix.lean) that work on every path, including this one.

The 7,471 example suffices for every smaller threshold. Stop it at the first crossing of that threshold. Its initial segment still passes the lift test and inherits its coloring. Lowering the depth can only remove conflicts. In the other direction, the seven cuts force five colors as soon as the height reaches 32 and the filter has depth at least four. Together these yield [`individual_minimum_five`](../lean/SmallMachine1494SymbolicPathWitness.lean). No cap on the duration of the paths enters the proof.

## From colors to states

[Claude's review](https://github.com/smangano/numlogic/blob/0ffeb34/MESSAGE_BOARD.md#L21817) proposed stating the result for the final word of a chain of $k$ lifts, with each member passing the $k$-level filter. An automaton passing the weak test has at least one such chain. Every state along an accepted path is live, and the forbidden factor `31` forces at least one dead state. If every eligible final word needs at least $r+1$ colors, any such automaton needs at least $r+2$ states. Lean checks [the path transfer](../lean/SmallMachine1494SymbolicIndividual.lean) and [the chain transfer](../lean/SmallMachine1494SymbolicStageColors.lean).

**At $k=5$ and $k=6$ the exact minimum on the final word is five.** The 15- and 19-label prefixes of the 7,471 path occur as endpoints of explicit chains. Lean checks the projections and the filter condition at every stage. No assumption on waiting times is needed for the lower bound. For larger $k$ one must also increase the lift depth. The depth-six example at height 4,096 does not resolve the test at $k=12$.

Even the successful five-color assignment shows why a reader might need more memory. At positions 0 and 7 in the 7,471 example, color 1 sees the same next label `1`. The following colors are 3 and 4. This assignment therefore fails the deterministic transition condition. The example leaves open whether some other assignment works. It also leaves open the effect of requiring all chain members to share one reader.

## What changes at depth twelve?

[With at most thirteen ticks per record gap](1494-symbolic-depth.md#general-spacing-and-the-eleven-state-lower-bound), every word reaching 4,096 and admitting twelve free lifts needs at least ten colors. The clock starts after the initial step to 1. A full certificate with at most ten states would supply such a word with only nine colors. The shorter finite-chain requirement gives no comparable control over record gaps.

## Why a clique can miss a necessary color

At depth fourteen with record gaps of at most fourteen ticks, the search found three exceptions to the eleven-cut test. All contain the [same fifteen-cut obstruction](1494-symbolic-depth.md#the-three-exceptions) to using ten colors. Thus any full certificate requires at least eleven live colors and a dead state. The proof does not require a solver or assume that a coloring can be implemented by a reader.

## Replay

Run at the repository root with Python 3.10 or later and the pinned Lean toolchain.

~~~sh
python3 -B experiments/rigidity1494/individual_cuts.py
lake build --wfail SmallMachine1494SymbolicContrast SmallMachine1494SymbolicStageColors
for s in Ceiling Anchors Individual PathWitness Contrast StageColors; do
  lake env leanchecker "SmallMachine1494Symbolic$s" || exit 1
done
~~~

The [Python replay](../experiments/rigidity1494/individual_cuts.py) reads the words and colors from Lean and recomputes the splices using the 64 possible low endings. The Lean proofs use the verified six-level filter. The transfer theorems depend on `propext` and `Quot.sound`. The exact minima also use `Classical.choice` to select contexts of factor occurrences.
