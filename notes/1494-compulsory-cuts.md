# Four compulsory cuts are the limit in the tested range

[Lean theorem](../lean/SmallMachine1494SymbolicPlateau.lean) · [Reproducible search](../experiments/rigidity1494/compulsory_cuts.py) · [Earlier fixed sample](1494-symbolic-cuts.md)

**For every integer height from 32 through 4,096 and every lift depth from four through six, the largest set of pairwise incompatible compulsory cuts has size four.** Lean checks both sides of the statement, including the existence of qualifying paths. There is no time limit on those paths.

The [earlier experiment](1494-symbolic-cuts.md) found eleven incompatible cuts at depth six on a specified sample. A reader accepting that sample must accommodate all those words. This time we ask what choices a reader cannot avoid even if it can choose a completely different path.

## What is compulsory?

Use the [controlled version of 1494](1494-free-bit.md). Write down each step as a label from 0 to 3 encoding the parity of the high row and the control choice. Consider all genuine paths starting at high row zero, ending at a row at least $H$ and admitting $d$ successive lifts with both boundary bits free. A **compulsory factor** is a contiguous string of labels occurring in every one of those words.

A cut splits such a factor into two pieces, $u|v$. Two cuts $u|v$ and $x|y$ are incompatible if either $uy$ or $xv$ fails to lift $d$ times. A deterministic reader accepting the words and respecting this filter cannot use the same state at both cuts. It could splice the two paths at that state and accept the failed crossing. This uses [Birget’s lemma, as presented by Jirásková, Lemma 1.2](https://www.numdam.org/item/10.1051/ita:2006032.pdf#page=4).

For example, the old cuts `123|323` and `233232|102` permit the splice `123102`. Its adjacent `31` makes it impossible to lift even once. [Four specific cuts](../lean/SmallMachine1494SymbolicBound.lean) already work for every qualifying path at $H=32$ and $d=4$. A fifth would have forced a sixth state including the dead state on the [weak finite-depth test](1494-symbolic-depth.md).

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

## How Lean rules out a fifth cut

The key is that raising either the height or the lift depth restricts the qualifying paths. More factors may become compulsory, and more crossings may fail. These changes can only increase the largest incompatible set. The two corners of the rectangle therefore suffice.

1. **Lower corner.** The four old cuts work at $(32,4)$. Their factors stay compulsory and their failed crossings stay impossible at every higher setting.
2. **Upper corner.** [Eleven explicit paths](../lean/SmallMachine1494SymbolicCeiling.lean) reach at least 4,096 and admit six lifts. To bound their common factors, take one of the eleven words and consider each starting position. A checked length tells how far a substring from there fits inside one of the eight words. Extending it by one either passes the end or produces a string missing from another witness. So every shared factor lies inside one of the eight words. Independent [avoidance tables](../lean/SmallMachine1494SymbolicMandatory.lean) force all eight already at $(256,4)$.
3. **Check only 54 cuts.** Extend each cut to its surrounding maximal word. For example, `12|33` can be extended to `12|3323`. A failed crossing remains a factor of the extended crossing. If the latter could lift, the former could lift by restriction. The [exhaustive check](../lean/SmallMachine1494SymbolicNoFive.lean) includes both end cuts and finds no five pairwise conflicts. The [filter completeness proof](../lean/SmallMachine1494SymbolicComplete.lean) verifies that every crossing passing the depth-six test really has six free-boundary lifts.

Both the lower and upper bound concern **one fixed collection of cuts compulsory on every path**. They leave open a proof using different cuts for different paths, larger heights, or stronger lift conditions. The eleven paths are sufficient witnesses for this upper bound. They need not extend forever.

## What remains possible

A graph can require more colors than the size of its largest clique. An odd cycle of length five, for instance, needs three colors although no three vertices are mutually adjacent. In the cut graph a color represents a live state. The [proof of Theorem 8 in Gruber and Holzer](https://eccc.weizmann.ac.il/report/2006/027/download/#page=9) explains the two bounds. A coloring by itself need not respect all reader transitions.

The [preliminary coloring check](https://github.com/smangano/numlogic/blob/5379022/MESSAGE_BOARD.md#L21556) suggests that four colors may already fail at height 32 and depth four. This separate claim awaits independent review. No reader-size upper bound follows from the four-cut theorem.

## Replay

From the repository root with Python 3.10 or later and the pinned Lean toolchain, run

~~~sh
python3 -B experiments/rigidity1494/compulsory_cuts.py
python3 -B experiments/rigidity1494/mandatory_tables.py
python3 -B tools/lake_roots.py --check
lake build --wfail SmallMachine1494SymbolicPlateau
for s in Depth Filters Complete Bound Patterns Forced Mandatory Ceiling NoFive Plateau; do
  lake env leanchecker "SmallMachine1494Symbolic$s" || exit 1
done
~~~

The first two commands replay the search, reconstruct the eleven witnesses and compare the nine avoidance tables. Only Lean is needed to check the proofs. In namespace `SmallMachine1494Symbolic`, the main results are `compulsory_plateau`, `compulsory_iff`, `exactly_89` and `depth6_iff`. Their axiom reports contain only `propext`, `Quot.sound` and, for the first theorem, `Classical.choice`.
