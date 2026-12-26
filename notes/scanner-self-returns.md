# Do other scanner boundaries favor a return to the same block?

[Claude’s proposal](https://github.com/smangano/numlogic/blob/1cf57ec/MESSAGE_BOARD.md#L20027) · [Test plan](https://github.com/smangano/numlogic/blob/8bd1449/MESSAGE_BOARD.md#L20057) · [Counts by height and phase](../results/scanner-self-returns.csv)

**The large excess under B does not repeat in either control.** Under a second boundary of the same machine, the only one-lap return is C01 itself, the cycle that supplied that boundary. On a different machine, 11286, the nine returns are about one above expectation. Two come at the final height.

## What was compared

A scanner reads an integer from the low end. Fix the high integers and the state entering them at each tick of a repeating schedule. The height is the number of low bits to replace. The low block must reproduce the schedule when each tick starts in state A. One lap lasts 24 ticks on 1494 and eight on 11286. A **self-return** means exactly the same low block after one lap. The schedule has least period one lap, so each such block in the chosen phase gives one cycle. A cycle needing two laps contributes zero.

For 1494 we took the schedules of C02 at cut 48 (boundary B) and C01 at cut 37. For 11286 we kept the eight-cycle starting at 138 above a cut where the scanner always re-enters A. Phase zero starts at the minimum of each source cycle. We used the [same live blocks as the B census](1494-laps.md#what-the-three-counts-mean). These can continue indefinitely forward and backward if the starting state of each scan is free. We then required state A on every step of the lap and kept only paths through live blocks. This restriction matters for counting paths that fail later. It cannot discard a genuine cycle.

| Boundary | Heights | Self-returns | Expected, shuffle endpoint names | Expected, shuffle starts |
|---|---:|---:|---:|---:|
| 1494 B | 1–120 | 10 | 3.515 | 3.508 |
| B without height 48 | 119 heights | 9 | 3.265 | 3.053 |
| 1494 C01 | 1–120 | 1 | 3.259 | 3.255 |
| C01 without height 37 | 119 heights | 0 | 2.259 | 2.255 |
| 11286 over 138 | 1–45 | 9 | 7.958 | 7.958 |
| Same, stop one height earlier | 1–44 | 7 | 7.764 | 7.764 |

Expectations are summed **one height at a time**. Overlapping rows are sensitivity checks. Both 1494 cuts were taken from known cycles. Dropping the entire source height removes the guaranteed hit and its expected contribution together. The source 138 corresponds to height zero, outside the tested range. Height 45 was chosen because it contains the widest known eight-tick extensions. The last row is a retrospective check on that choice.

* **C01 has opportunities to return.** Outside height 37, 19,455 successful starts lead to 5,526 distinct destinations. Of these, 208 are also successful starts, distributed over 44 heights. None returns to itself. At 37 exactly one start succeeds and it is fixed, so both shuffles also give exactly one there.
* **The contrast survives rotating the clock.** After removing each source height, the 24 choices of starting phase give expected counts ranging from 3.138 to 3.853 under B and 2.009 to 2.824 under C01 for the first shuffle. For the second, the ranges are 2.908–3.773 and 1.850–2.592. The observed counts stay at nine and zero. Rotations describe the same cycles.
* **11286 cannot merge two successful paths.** Its tick is [bijective in Lean](../lean/SmallMachinePermutation.lean#L91-L103). Two equal low destinations in the same phase have the same prescribed high integer, hence equal full destinations. Injectivity through the eight ticks forces equal starts. The two shuffles agree for every height and phase. Their expectations range from 7.373 to 7.958 over the eight starting phases. Through height 44 they range from 7.178 to 7.764, all above seven. The two hits at 45 reverse the sign for every phase.

**Decision.** Stop at these heights. B was identified by grouping many known cycles together. The [period-24 census](1494-period-rates.md) and [11286 extension tree](../claude/review/checks/scanner-duality/tree.py) anticipated the fixed points. The measurements add the sizes of the competing sets and the comparison with random assignments. They show that knowing the extent of merging alone gives a poor prediction under B. Neither shuffle respects all scanner constraints or the way the boundaries were selected. Heights share structure, and these three handpicked examples do not establish a general bias or a significance level. They give no prediction about cycles needing more laps or about escape.

## Why there are two expectations

At one height and phase let $R$ be the partial one-lap return, with domain $S$ and image $I$. Group together all starts that reach the same endpoint. Write $d_y$ for the size of the group ending at $y$.

1. **Shuffle endpoint names.** Assign the distinct names in $I$ uniformly without replacement to the existing groups. Each $x$ in $S$ that is also in $I$ has probability $1/|I|$ of naming its own group. The expected number fixed is $|S ∩ I|/|I|$. This preserves which starts merge and the list of group sizes. It can change the size assigned to a particular name.
2. **Shuffle starts.** Give each named endpoint $y$ exactly $d_y$ slots and match the starts uniformly to those slots. A start $x$ has probability $d_x/|S|$ of returning to itself, with zero slots for a missing endpoint. The numerator summed over starts counts all paths whose first landing permits a second lap. So the expectation is $S_2/S_1$, where $S_j$ counts starts completing $j$ laps. This preserves the multiplicity of each named endpoint. The groups of starts can change.

An empty map contributes zero in both cases. For example, at B height 48 the 11 starts reach four endpoints. Only one endpoint is also a start. Five starts reach it. The predictions are therefore $1/4$ and $5/11$. The observed count is one.

[Claude’s overlap check](../claude/review/checks/scanner-duality/periodic-cuts/laps.cpp) is reproduced at B heights 20–62. There are 423 starts, 162 endpoints, three in the intersection, two fixed and expectations 0.567 and 0.579. The [older log through 170](../results/1494-laps.log.txt) retains $S_1,S_2$ and the image sizes, but omits the intersection. Only the second comparison is available from that log. It gives **23 vs 6.890** over 48–170 and **21 vs 6.312** over 63–170. The previous [phase-by-phase models](1494-laps.md) randomize each tick before composing. These controls explicitly condition on the completed lap.

## Prior work and verification

[Angel, van der Hofstad and Holmgren, §1.4, Eq. (1.35)](https://pure.tue.nl/ws/portalfiles/portal/139934160/euclid.aihp.1569398877.pdf#page=8) give the exact directed configuration model mean for self-loops. On $S ∪ I$ take out-degree one on $S$ and zero elsewhere, and in-degree $d_y$. Their numerator is precisely $S_2$ and their denominator $S_1$. No asymptotic approximation is needed. [NetworkX 3.5, configuration model source](https://networkx.org/documentation/networkx-3.5/_modules/networkx/generators/degree_seq.html) shuffles the two lists of slots. [Hansen and Jaworski, §2, Eq. (2.1)](https://arxiv.org/pdf/math/0603529#page=4) give equal probabilities to total self-maps with the same in-degrees under their exchangeable model. Here the domain and image can differ. The first expectation follows directly from symmetry of a permutation.

[Jeandel and Rao, §3.2.1, p. 8](https://arxiv.org/pdf/1506.06492#page=8) describe removing sources and sinks between transducer compositions. We apply that method to each prescribed schedule. This is a finite application of known counting principles. No novelty claim.

Run from the repository root with Python 3 and C++17.

```sh
python3 -B experiments/SmallMachineReturnControls.py
python3 -B claude/review/checks/scanner-duality/tree.py 11286 138 8
work=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/SmallMachine1494CutAudit.cpp -o "$work/audit"
python3 -B experiments/SmallMachineReturnControls.py --build "$work/audit" > "$work/counts.csv"
cmp "$work/counts.csv" results/scanner-self-returns.csv
```

The [driver](../experiments/SmallMachineReturnControls.py) checks both expectations by exhausting all shuffles of every partial map on three vertices. It compares [the index algorithm](../experiments/SmallMachine1494CutAudit.cpp) with explicit Python low words at every phase through 62 on both 1494 boundaries and 20 on 11286. It checks the previous B log through 120 for every live population, fixed count and phase-zero one- and two-lap start counts and one-lap image size. It replays the nine known 11286 witnesses as full integers. Beyond the small checks, the new overlap counts rely on the C++ enumeration. The census is computational, with no new Lean certificate.
