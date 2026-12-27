# Four pairwise conflicts, five colors and six reader states on 1494

[Clique theorem](../lean/SmallMachine1494SymbolicPlateau.lean) · [Color theorem](../lean/SmallMachine1494SymbolicPalette.lean) · [Reader bound](../lean/SmallMachine1494SymbolicSix.lean) · [Reproducible search](../experiments/rigidity1494/compulsory_cuts.py) · [Earlier fixed sample](1494-symbolic-cuts.md)

**For every integer height from 32 through 4,096 and every lift depth from four through six, the largest set of pairwise incompatible compulsory cuts has size four, yet coloring the whole conflict graph requires exactly five colors.** A complete deterministic reader passing the weak test at any depth of five or more therefore needs at least six states, including a dead state. Lean checks these statements and the existence of qualifying paths throughout the tested rectangle. There is no time limit on those paths.

The [earlier experiment](1494-symbolic-cuts.md) found eleven incompatible cuts at depth six on a specified sample. A reader accepting that sample must accommodate all those words. This time we ask what choices a reader cannot avoid even if it can choose a completely different path.

## What is compulsory?

Use the [controlled version of 1494](1494-free-bit.md). Write down each step as a label from 0 to 3 encoding the parity of the high row and the control choice. Consider all genuine paths starting at high row zero, ending at a row at least $H$ and admitting $d$ successive lifts with both boundary bits free. A **compulsory factor** is a contiguous string of labels occurring in every one of those words.

A cut splits such a factor into two pieces, $u|v$. Two cuts $u|v$ and $x|y$ are incompatible if either $uy$ or $xv$ fails to lift $d$ times. A deterministic reader accepting the words and respecting this filter cannot use the same state at both cuts. It could splice the two paths at that state and accept the failed crossing. This uses [Birget’s lemma, as presented by Jirásková, Lemma 1.2](https://www.numdam.org/item/10.1051/ita:2006032.pdf#page=4).

For example, the old cuts `123|323` and `233232|102` permit the splice `123102`. Its adjacent `31` makes it impossible to lift even once. [Four specific cuts](../lean/SmallMachine1494SymbolicBound.lean) already work for every qualifying path at $H=32$ and $d=4$. A fifth pairwise incompatible cut would have been sufficient to force a sixth state on the [weak finite-depth test](1494-symbolic-depth.md). Coloring gives that lower bound without a fifth such cut.

## What happened when the height increased?

The search doubled the height and tried all three depths at each height. The counts agreed across depths in every row.

| Height tested | Nonempty compulsory factors | Maximal factors under containment | Largest pairwise incompatible set |
|---:|---:|---:|---:|
| 32 | 67 | 4 | 4 |
| 64 | 78 | 6 | 4 |
| 128 | 85 | 7 | 4 |
| 256, 512, 1,024, 2,048, 4,096 | 89 | 8 | 4 |

The first three factor counts are computational. Lean verifies the last column throughout the entire integer interval and the complete list of compulsory factors from 256 through 4,096. The **89** nonempty factors in that interval are precisely the nonempty substrings of these eight words.

~~~text
002       021       02330        21200
123323    0230302   21020230     233232102
~~~

For each threshold the search finds a qualifying word. Any compulsory factor must occur in it. To check a candidate, track the row, the filter state and the longest current suffix matching a prefix of the candidate. This last component is the finite-pattern matching construction of [Mohri, Theorem 1, PDF p. 6](https://cs.nyu.edu/~mohri/pub/njc.pdf#page=6). Stop a branch if the filter rejects or the pattern occurs. Reaching the threshold on a remaining branch refutes necessity. Closing a finite set of configurations below the threshold proves necessity, even for arbitrarily long paths.

## How Lean rules out a fifth pairwise incompatible cut

The key is that raising either the height or the lift depth restricts the qualifying paths. More factors may become compulsory, and more crossings may fail. These changes can only increase the largest incompatible set. The two corners of the rectangle therefore suffice.

1. **Lower corner.** The four old cuts work at $(32,4)$. Their factors stay compulsory and their failed crossings stay impossible at every higher setting.
2. **Upper corner.** [Eleven explicit paths](../lean/SmallMachine1494SymbolicCeiling.lean) reach at least 4,096 and admit six lifts. To bound their common factors, take one of the eleven words and consider each starting position. A checked length tells how far a substring from there fits inside one of the eight words. Extending it by one either passes the end or produces a string missing from another witness. So every shared factor lies inside one of the eight words. Independent [avoidance tables](../lean/SmallMachine1494SymbolicMandatory.lean) force all eight already at $(256,4)$.
3. **Check only 54 cuts.** Extend each cut to its surrounding maximal word. For example, `12|33` can be extended to `12|3323`. A failed crossing remains a factor of the extended crossing. If the latter could lift, the former could lift by restriction. The [exhaustive check](../lean/SmallMachine1494SymbolicNoFive.lean) includes both end cuts and finds no five pairwise conflicts. The [filter completeness proof](../lean/SmallMachine1494SymbolicComplete.lean) verifies that every crossing passing the depth-six test really has six free-boundary lifts.

Both the lower and upper bound concern **one fixed collection of cuts compulsory on every path**. The [individual-path test](1494-individual-cuts.md) treats cuts chosen after the path is known. Larger heights and stronger lift conditions remain separate questions. The eleven paths are sufficient witnesses for this upper bound. They need not extend forever.

## Why five colors force six states

The **clique number** asks how many cuts all conflict with one another. The **chromatic number** asks how few colors can label *all* cuts without putting the same color at the two ends of an edge. The second number can be larger. [Claude independently checked the difference on this graph](https://github.com/smangano/numlogic/blob/74708a3/MESSAGE_BOARD.md#L21592).

Suppose a reader passes the [weak depth-$k$ test](1494-symbolic-depth.md) for some $k\ge 5$. Its chain gives a genuine accepted word reaching $2^k\ge 32$. Its factors must pass the four-level filter. For each cut in a compulsory factor, choose one occurrence and color the cut by the reader state reached there. These states are live because the rest of the word leads to acceptance. Two occurrences with the same state can exchange continuations, so neither crossing can fail. [Lean checks this reasoning](../lean/SmallMachine1494SymbolicColoring.lean) even when the chosen occurrences have different surrounding words.

Just seven cuts force five live colors. The vertical bar marks where to exchange continuations.

~~~text
Two adjacent hubs      233|232102     210|20230

Five-cycle             12|3323  —  123|323  —  233232|102
                           |                       |
                       2332|32102  ——————————  21|020230
~~~

Each hub conflicts with every vertex of the cycle. The hubs use two different colors, leaving only two if four were enough. Alternating those two around the cycle brings the same color to the two ends of its closing edge. Thus the cycle needs three more colors. [Lean checks all 16 required edges](../lean/SmallMachine1494SymbolicSix.lean) using the four-level filter. The state reached after `31` is dead because no accepted word can contain that pair. This gives **at least six states** for every $k\ge 5$, even if each depth uses a different reader.

In the other direction, [five lists of filter states](../lean/SmallMachine1494SymbolicPalette.lean) color every cut of the eight maximal words. A cut can take a color if its left part leads to a listed state and its right part succeeds from **every** state on that list. Lean checks all 54 cuts. Any shorter compulsory cut can inherit a color from a containing cut, since the shorter crossing is a factor of the longer one. This proves the exact chromatic number for the entire rectangle.

A coloring assigns colors to cuts without specifying how reading each label changes the color. A deterministic reader has to respect those transitions too, as in [Heule and Verwer, §3](https://www.cs.cmu.edu/~mheule/publications/DFA_ICGI.pdf#page=6). This leaves undecided whether six states suffice for the weak test. The [stronger condition of closure under lifts](1494-symbolic-depth.md#general-spacing-and-the-eleven-state-lower-bound) requires at least eleven states in Lean.

## Which ticks are fixed?

[Claude proposed](https://github.com/smangano/numlogic/blob/74708a3/MESSAGE_BOARD.md#L21601) comparing the **time sequence of labels** from both ends. Stop at the first row at least $H$. In one run start at the literal first tick. In the other remove the initial waits at zero, keeping the first departure and permitting every later return to zero. Both runs allow paths of arbitrary duration.

At all 24 height and depth combinations, the literal prefix is empty. The only common prefix after trimming is `1`. That label records the departure from zero. The common suffix is the same with either start convention. A dash below means empty. These are exact **computations** at the listed thresholds.

| Height | Shortest length | Common suffix at depth 4 | Common suffix at depths 5 and 6 | Colors for both ends after trimming |
|---:|---:|:---:|:---:|---:|
| 32 | 15 | `02303` | `02303` | 2 |
| 64 | 19 | `212` | `212` | 1 |
| 128 | 23 | `023` | `023` | 2 |
| 256 | 27 | `02` | `02` | 1 |
| 512 | 31 | — | `0` | 1 |
| 1,024 | 35 | — | — | 1 |
| 2,048 | 39 | — | — | 1 |
| 4,096 | 43 | — | — | 1 |

No isolated label beyond those strings was fixed at any offset present in every path. Even pooling all the nonempty end patterns from the eight heights at one depth gave **clique number two and chromatic number two** at each of the three depths. In particular, the compulsory string `123323` can move in time. A common prefix in the binary expansion of a record row is a separate spatial observation.

[The script](../experiments/rigidity1494/anchored_cuts.py) constructs all reachable pairs of a row below $H$ and a live lift-filter state. A crossing ends the path. Remove states that cannot reach a crossing, then follow sets of states one step at a time, starting from either end. Revisits count at every distance. A label is forced at an offset precisely when only one label is possible there. Once a shortest path runs out of labels, no further offset is present in every path. A second construction runs the arithmetic scanner directly with all $2^d$ possible low endings and checks the entire sets of possible labels. Matching cliques and colorings certify each reported graph value.

**Why the test stops here.** [Lean proves](../lean/SmallMachine1494SymbolicAnchors.lean) that for *any* positive height and any depth the set of common factors is unchanged by stopping at first arrival and stripping initial waits. Every qualifying path contains such a normalized segment, and that segment qualifies on its own because free lifts restrict to factors. Hence a word fixed at a specific offset is already a compulsory factor. The same five colors work even when cuts come from different thresholds through 4,096 at a common depth of at most six. Swapping tails guarantees acceptance by the reader. It need not preserve genuine paths or first arrivals. Requiring those extra properties of a crossing would change the test.

The experiment stops at the planned heights. It gives no permanent bound on compulsory factors at larger heights, and variable labels can still obey joint constraints.

## Replay

From the repository root with Python 3.10 or later and the pinned Lean toolchain, run

~~~sh
python3 -B experiments/rigidity1494/compulsory_cuts.py
python3 -B experiments/rigidity1494/mandatory_tables.py
python3 -B experiments/rigidity1494/anchored_cuts.py
python3 -B tools/lake_roots.py --check
lake build --wfail SmallMachine1494SymbolicAnchors
for s in Depth Filters Complete Bound Patterns Forced Mandatory Ceiling NoFive Plateau \
  Gaps Coloring Six Palette Anchors; do
  lake env leanchecker "SmallMachine1494Symbolic$s" || exit 1
done
~~~

The first two commands replay the original search, reconstruct the eleven witnesses and compare the nine avoidance tables. The third checks the positional table. Only Lean is needed for the proofs. In namespace `SmallMachine1494Symbolic`, see `compulsory_plateau`, `compulsory_iff`, `exactly_89`, `depth6_iff`, `compulsory_chromatic_five`, `Recognizer.Passes.at_least_six`, `compulsory_first_iff` and `anchored_five_colorable`. The coloring and six-state results use only `propext` and `Quot.sound`. The normalization and anchored bounds also use `Classical.choice`.
