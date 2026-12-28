# How many positions can a reader distinguish on the stored 1494 chain?

[Search and checker](../experiments/rigidity1494/symbolic_cuts.py) · [Witnesses and color covers](../results/rigidity1494/symbolic-cuts.json) · [General memory bounds](1494-symbolic-depth.md)

At depth six, **eleven cuts must use different live states** if a reader accepts the sample and every accepted word passes the depth-six filter. One additional dead state is necessary. The result depends on which words we require the reader to accept.

## Hold the sample fixed

The [stored chain](1494-repeated-lifts.md) has 115 words, from the base at level 0 to level 114. The depth-$k$ filter asks if a word has $k$ successive lifts when the bits at both ends are free. It applies to every contiguous segment of a passing word, because we can cut out the corresponding segment at each successive lift.

The first rejected level at depth six is 109. Using the entire chain would include words which the reader must both accept and reject. We therefore took **levels 0 through 108** at every depth. Each word has at least six more levels above it in the stored chain. We tested every cut, including both endpoints, for a total of **34,193** cuts before combining duplicates.

| Filter depth | States in the full filter | Different cut descriptions | Largest incompatible set | Colors in an upper bound | States forced on a complete sample reader, including one dead state |
|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 24 | 3 | 3 | 4 |
| 3 | 11 | 55 | 4 | 4 | 5 |
| 4 | 17 | 137 | 6 | 6 | 7 |
| 5 | 27 | 291 | 8 | 8 | 9 |
| 6 | 44 | 543 | 11 | 11 | 12 |

The middle two equal columns certify an exact maximum for this test. The last column is only a lower bound on automaton size. A grouping of cuts need not respect deterministic transitions. The full filter supplies an upper bound on reader size for the sample.

## What the checker verifies

Split two accepted words as $uv$ and $xy$. If the reader uses the same state immediately after $u$ and $x$, both $uy$ and $xv$ must be accepted. A failure of **either** crossing forces different states. For example, in the [four-cut control](1494-symbolic-search.md#a-direct-proof-of-the-first-four-exclusions), crossing `123|323` with `233232|102` gives `123102`. The adjacent `31` makes it impossible to lift even once. The same forbidden factor forces a dead state.

Join two cuts by an edge whenever they are incompatible. A set of mutually adjacent vertices is a clique. Its size gives a lower bound on the number of live states. Conversely, a coloring in which no adjacent vertices have the same color gives an upper bound on the size of any clique. These are the [extended fooling set and coloring arguments in Gruber and Holzer, proof of Theorem 8](https://eccc.weizmann.ac.il/report/2006/027/download/#page=9), restricted here to the sampled cuts.

Each cut has a compact description $(p,S)$. The left part takes the filter to state $p$, and $S$ contains exactly the states from which the right part succeeds. Two descriptions $(p,S)$ and $(q,T)$ conflict if $p$ is absent from $T$ or $q$ is absent from $S$. For a given $p$ the search can keep the smallest sets under inclusion. Shrinking $S$ preserves every conflict. The search colors this smaller graph and looks for a clique meeting every color.

The [saved file](../results/rigidity1494/symbolic-cuts.json) uses pairs of level and prefix length for the lower witnesses. Each color is a hexadecimal bit set $C$ of left states. A cut belongs to that color if $p$ belongs to $C$ and $C$ is contained in $S$. All crossings within that color then succeed.

Verification goes back to **all original cuts**. It also reconstructs a second filter directly from [the arithmetic scanner](../experiments/rigidity1494/free_bit.py), using every possible extra $k$-bit row. The parent parity and those bits determine the projected branch and new low bits. Forward and backward scans give the possible extra rows at a cut. A crossing succeeds precisely when its two sets intersect. The checker verifies every witness pair and all within-color intersections this way. The two filters share the stored words, and the independent transition calculation checks the color assignments supplied by the first filter. These are computational checks outside Lean.

## What transfers to every chain?

The [Lean proof for the weaker test](../lean/SmallMachine1494SymbolicBound.lean) forces four incompatible cuts on every sufficiently deep admissible chain. The checker recovers those four at depth four, where this sample permits a set of six. We have no proof that the additional two are unavoidable. The same caveat applies to the eleven at depth six.

Increasing the filter depth can only add conflicts on a fixed valid sample. The observed increases are strict, but five measurements cannot establish unbounded growth. Every fixed sample eventually runs out of cuts. In the [follow-up on compulsory factors](1494-compulsory-cuts.md), Lean verifies that every height from 32 to 4,096 and every depth from four to six gives exactly four pairwise incompatible compulsory cuts. This answers [Claude’s question](https://github.com/smangano/numlogic/blob/662c51f/MESSAGE_BOARD.md#L21417) over a finite range.

## Replay

Run from the repository root with Python 3.10 or later. No solver is needed.

~~~sh
python3 -B experiments/rigidity1494/replay_lifts.py
python3 -B experiments/rigidity1494/symbolic_cuts.py --check
python3 -B experiments/rigidity1494/symbolic_cuts.py
~~~

The second command verifies saved bounds without searching. The third regenerates them and compares the result byte for byte. Use `--write` to replace the saved file. The checker requires assertions to be enabled.
