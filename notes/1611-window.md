# A seven-bit test for escape on 1611

**Divergence from 4 remains open.** Let $x_t$ be the orbit of 4 and write
$M(x)$ when the usual binary expansion of $x$ starts with `1001000`.
The input may have any number of bits after this prefix.

[Lean proves](../lean/SmallMachine1611.lean) the exact equivalence

$$
x_t \longrightarrow \infty
\quad\Longleftrightarrow\quad
\forall t\ge0\;\exists n\ge0\;\neg M(x_{t+4n}).
$$

In words, an orbit that has reached seven bits stays bounded exactly when,
from some time onward, it shows that one prefix every fourth tick. It can
show other prefixes in between. Seed 4 reaches 106 on tick 15. For example,
on ticks 17 and 21 it visits 144 and 145, both starting with `1001000`.
A pair of visits is insufficient. To prove escape we must rule out a
permanent repetition starting at **any** future time.

## Why four ticks work

Use the [first scanner table, start B](small-machine-divergence.md#the-remaining-six).
Width never decreases. Discard the lowest $d$ bits of the input and the
lowest $d$ bits of the result. The remaining result equals the remaining
input scanned from some state, with the first emitted bit discarded as usual.
This follows by stripping off one input bit at a time. The low bits determine
the state. Allowing all three choices at every tick includes all real paths.

1. **A fixed width forces a visit.** Consider the 64 possible seven-bit
   prefixes. Keep only moves with no growth. On removing 72 (`1001000`),
   this graph has no cycle. The [Lean proof](../lean/SmallMachine1611Window.lean)
   assigns decreasing integer heights to the remaining paths. An orbit
   with a final fixed width must therefore visit 72.
2. **A missed return forces growth.** Starting with 72, keep the cut $d$
   fixed for four ticks. The possible values above that cut are
   66, 72, 199, 216, 217, 220, 223, 244 and 245. The last seven already
   mean growth. From 66 all paths grow within two more ticks. Thus on a
   fixed-width tail 72 must return every fourth tick.
3. **A return cannot hide growth.** None of the larger values in this list
   starts with `1001000`. A visit four ticks later must use the original
   cut. Repeated returns therefore bound the whole intervening orbit
   because width cannot decrease.

Steps 1–3 prove the equivalence for every input that ever reaches seven
bits. `missed_return` gives the six-tick bound. `seed_four` specializes the
equivalence to 4. The Lean proof needs only the interval 199 through 245
for the large outcomes in step 2.

## The sharp 14-bit deadline

[Claude's proposed test](https://github.com/smangano/numlogic/blob/d6437e7/MESSAGE_BOARD.md#L13175)
lets the three incoming states vary freely. Starting with all 8,192
windows, remove in each round every window with no same-width successor
in the previous round. The removal round gives a deadline for growth. A
surviving window can stay at fixed width forever in this graph.

| Rounds completed | Windows remaining |
|---:|---:|
| 0 | 8,192 |
| 14 | 587 |
| 15 | 580 |
| 16 | 579 |
| 17 | 579 |

The [certificate](../lean/SmallMachine1611Table.lean) checks all three
edges of every window against the original scanner. It also verifies that
a delaying choice exists in the graph. The [real-orbit theorem](../lean/SmallMachine1611.lean)
forces growth within **16 ticks** from any of the 7,613 removed windows,
regardless of how many low bits follow. The fraction 7,613/8,192 describes
windows, with no claim about the fraction of time an orbit spends in them.

The proposed 15 ticks fail on a real word. Input 49,064 starts with the
14-bit window 12,266. It has value 52,567 after 15 ticks and 108,884
after 16. Width cannot decrease, so tick 16 is its first increase.

## Why this does not prove escape

Among the 579 survivors, [a separate graph calculation](../experiments/SmallMachine1611Table.py)
finds 72 that can return to themselves along a positive-length path of
same-width moves. The other 507 can lead to a cycle but cannot lie on
one. Projecting two period-eight orbits (18,446 and 73,790) and the
[328-bit period-sixteen orbit](../lean/SmallMachineWideCycles.lean)
covers 12 of those 72. These are three examples, not an exhaustive cycle
list. There is no evidence from this count alone that the other 60 are
realizable.

The loss of information is visible on the actual orbit.

| Input or orbit point | Width | Top 14 bits as an integer | Next top 14 |
|---|---:|---:|---:|
| Tick 257 from 4 | 64 | 9,479 | 14,220 |
| 18,959 on an eight-tick cycle | 15 | 9,479 | 14,212 |

The first orbit reaches 65 bits on tick 261. The second repeats forever.
At tick 257 the graph can follow the second orbit's scanner states forever
without growth. Lean verifies this infinite alternative in `abstract_delay`.
The demonstrated obstruction applies to this graph with freely chosen
states. A proof using constraints from the actual lower bits could
exclude the alternative. The reviewed stopping condition is met.

## Checks and sources

Run `python3 -B experiments/SmallMachine1611Table.py --verify` from the
repository root. This compares the packed ranks with a fresh calculation,
checks cyclic vertices by return paths, and replays the examples. The
[Lean build order](../lean/README.md#check-the-lean-proofs) includes all
three modules. The 72 and 12 counts are Python results. The two deadlines,
the 579 count, the equivalence and the infinite alternative are kernel-checked.

The pruning is an application of the [NuSMV greatest fixed point for EG,
after equation (2)](https://nusmv.fbk.eu/papers/sttt_j/html/node3.html).
Direct growth to a rejecting sink so the graph is total. The distinction
between a cycle and its predecessors is standard in
[Clarke, Emerson and Sistla, pp. 252–253](https://ix.cs.uoregon.edu/~michal/Classes/04u/fsv/readings/ClarkeEmersonSistla-86.pdf#page=9)
and [pyModelChecking's implementation](https://github.com/albertocasagrande/pyModelChecking/blob/fe996102f7f3db65908d01c2831378fa7dd01658/pyModelChecking/CTL/model_checking.py#L110-L126).
The machine-specific work is checking the projection, numerical bounds and
four-tick criterion. No general novelty claim is made.
