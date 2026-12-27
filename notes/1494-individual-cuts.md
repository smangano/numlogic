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

## Can eleven colors respect deterministic transitions?

At depth 15, [Claude’s three examples](https://github.com/smangano/numlogic/blob/af5f26b/claude/review/checks/rigidity/cheapest/results.txt#L65-L73) all reach row 59,770. Let $v$ be the [69-label suffix](1494-symbolic-depth.md#the-three-exceptions) followed by `3000`. The three words are $v$, $122v$ and $130122v$. These are the three entries with eleven colors in the [gap-16 table](https://github.com/smangano/numlogic/blob/d73995b/claude/review/checks/rigidity/cheapest/results.txt#L93-L101), matching the lengths and edge counts of the earlier gap-14 listing. The following check takes those words as inputs. It does not enumerate all paths.

Number cuts from zero to the length of the word. Keep the crossing test and add the [equal-successor rule from DFA identification](https://www.cs.ru.nl/~sicco/papers/alt12.pdf#page=5). For each word $w$ we ask whether there is a coloring $c$ by at most eleven colors with

$$
c(i)=c(j)\quad\text{and}\quad w_i=w_j\quad\Longrightarrow\quad c(i+1)=c(j+1).
$$

Here $w_i$ is the **next** label after cut $i$, including both parity and control. The last cut participates in crossings but has no next label. Each word gets its own coloring and transition table.

| Word | Labels | Conflicting pairs | Ordinary eleven-coloring | Deterministic eleven-coloring |
|---|---:|---:|---|---|
| $v$ | 73 | 1,643 | Yes | No |
| $122v$ | 76 | 1,795 | Yes | No |
| $130122v$ | 79 | 2,006 | Yes | No |

For example, the first ordinary coloring printed by the [diagnostic](../experiments/rigidity1494/deterministic_cuts.py) assigns color 1 at cuts 0 and 17. Both next labels are `1`. The next colors are 7 and 4, respectively. A deterministic transition table has only one entry for that combination. This example rules out one assignment. The negative column requires ruling out **all** assignments.

**Computed.** The diagnostic builds the graph by propagating the 32,768 possible low endings forward and backward. For a cut $i$, let $F_i$ be the endings reachable after the prefix and $B_i$ the possible starts of the suffix. A pair conflicts if $F_i\cap B_j$ or $F_j\cap B_i$ is empty. One search assigns colors to cuts by backtracking, keeping a partial transition table. Unused colors have no entries in the table and are interchangeable, so only one fresh color needs to be tried at a time. The optional Z3 check uses the same arithmetic graph and a separate encoding. It fixes the names on ten mutually conflicting cuts and asks for integer colors 0 through 10 with one function per label. Both checks permit ordinary coloring and reject deterministic coloring in all three cases.

**Lean.** [`successorRule_iff`](../lean/SmallMachine1494SymbolicDeterminism.lean) proves equivalence to a single transition function on the observed word, with unused transitions filled arbitrarily. `Recognizer.deterministic_colors` follows one fixed occurrence inside an accepted word and uses the same injection of live states into colors at every cut. `DeterministicColors.suffix` shows that removing a prefix preserves the property. Consequently, an exclusion on $v$ suffices for all three. The actual negative searches are computational. The kernel-checked bound for full certificates remains [twelve states](1494-symbolic-depth.md#how-fifteen-cuts-force-twelve-states). The following independent computational replay addresses the other paths.

### Does depth 15 suffice for thirteen states?

**Yes, by a computer-assisted argument.** A full certificate with at most twelve states would have at most eleven live colors. The [spacing theorem](1494-symbolic-depth.md#general-spacing-and-the-eleven-state-lower-bound) supplies a normalized factor reaching at least 32,768 with at most sixteen ticks between records, including the final record. The length is therefore at most $1+15\cdot16=241$. Following that same factor in the accepted padded word gives a deterministic coloring on its cuts.

[Claude’s enumeration](https://github.com/smangano/numlogic/blob/4931057/MESSAGE_BOARD.md#L22195) and the [arithmetic replay](../experiments/rigidity1494/check_thirteen.py) both found 13,549 nodes counting the empty word and excluding failed filter steps. The arithmetic check tracks all 32,768 possible low endings. It sees 9,753 forks, 1,140 missed record deadlines and 2,647 prefixes with twelve mutually conflicting cuts. The last eight words agree with Claude’s table in length and conflict count. Five already fail ordinary eleven-coloring. The other three are exactly the examples above. Z3 rejects deterministic eleven-coloring on all eight. There is no independent length limit in the replay.

This excludes full certificates with at most twelve states, subject to the computational checks. The depth-15 enumeration, its filter and the negative solver results have yet to be verified in Lean. This does not prove that a thirteen-state reader exists.

## Replay

Run at the repository root with Python 3.10 or later and the pinned Lean toolchain.

~~~sh
python3 -B experiments/rigidity1494/individual_cuts.py
python3 -B experiments/rigidity1494/deterministic_cuts.py
# Optional second encoding, tested with Z3 4.15.4
python3 -B experiments/rigidity1494/deterministic_cuts.py --z3
# Full depth-15 review, requires Z3
python3 -B experiments/rigidity1494/check_thirteen.py
lake build --wfail SmallMachine1494SymbolicDeterminism
lake env leanchecker SmallMachine1494SymbolicDeterminism
lake build --wfail SmallMachine1494SymbolicContrast SmallMachine1494SymbolicStageColors
for s in Ceiling Anchors Individual PathWitness Contrast StageColors; do
  lake env leanchecker "SmallMachine1494Symbolic$s" || exit 1
done
~~~

The [Python replay](../experiments/rigidity1494/individual_cuts.py) reads the words and colors from Lean and recomputes the splices using the 64 possible low endings. The Lean proofs use the verified six-level filter. The transfer theorems depend on `propext` and `Quot.sound`. The exact minima also use `Classical.choice` to select contexts of factor occurrences.
