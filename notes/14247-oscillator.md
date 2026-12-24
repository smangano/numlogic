# Why the deletion-free scanner of 14247 always settles

24 December 2026 · [Claude’s block description](14247-rewriting.md#1-the-machine-as-a-block-substitution) · [Lean theorems](../lean/SmallMachine14247Periodic.lean)

**Every finite positive input eventually has least period four under $G$.**
Zero is fixed. For $0\le x<2^n$, at every time $t\ge 20n+1$,

$$G^{t+4}(x)=G^t(x).$$

The deadline is sufficient. It can be much larger than the actual entry time.
The question was how to rule out a word that settles at every fixed position
while its unsettled part keeps moving upward forever. Two speed bounds do it.
In twenty ticks the low end can account for 25 cells, while the high end
can add at most 24. Each such interval closes at least one cell of the
initial gap.

## The machine and its cycles

Read **low bit first** and pad the high end with zeros forever. For example,
the value 5 begins with `10100`. The scanner starts in state C and keeps
every output bit. Each input block below returns it to C.

| Input | Output |
| --- | --- |
| `0` | `0` |
| `11` | `10` |
| `100` | `111` |
| `101` | `111` |

Claude [identified four phases](https://github.com/smangano/numlogic/blob/75d7910/notes/14247-rewriting.md#2-what-g-does-alone)
and tested the proposed description through width 18. Here is a single
five-cell tile going through its cycle.

```text
low bit first    11110  →  10100  →  11100  →  10111  →  11110
value              15        5         7        29        15
```

A **tiled word** is a concatenation of single zeros and any of these
five-cell tiles, allowing high zero padding. Each tile starts and ends in
state C on every pass, so it can cycle independently of its neighbors.
In particular the lowest tile of a positive tiled word prevents any
return in one, two or three ticks. Every positive word remains positive
because the lowest 1 survives.

## How the low end settles

A low zero separates immediately since $G(2y)=2G(y)$. For odd inputs only
16 choices of the low five bits are possible. The scanner reads them
before it sees any higher bits. Lean checks that after **four** ticks their
value belongs to $\{15,5,7,29,23\}$. The last value matters. It corresponds
to `11101`, which parses as `11 | 101` and becomes `10 | 111`, or 29.
All five choices already leave the scanner in C. Thus if
$G^4(x)=r+32y$ with $0\le r<32$, then for every $j\ge0$,

$$G^{4+j}(x)=G^j(r)+32G^j(y).$$

For $j\ge1$ the first term is a tile. We can start the clock for $y$ at tick
four, even if the low tile takes five ticks to settle. For instance
$G^4(27)=119=23+32\cdot3$ and $G^5(27)=61=29+32\cdot1$.

The precise statement, called [`close`](../lean/SmallMachine14247Periodic.lean), is

$$G^{4k}(x)<2^{5k}\quad\Longrightarrow\quad G^{4k+1}(x)\text{ is tiled}.$$

Induct on $k$, and within each $k$ on the input. If $k=0$ the inequality
forces $x=0$. Zero is immediate at every $k$. For a positive even input
divide out a low zero and apply the same claim to the smaller input.
For an odd input and $k>0$, use the independent suffix above with
$j=4(k-1)$. The hypothesis forces $G^{4(k-1)}(y)<2^{5(k-1)}$.
The induction hypothesis tiles the suffix one tick later. The first
five cells are then a tile too. The extra tick is paid **once**.

This already proves that the periodic words are exactly the tiled words.
If a word returns after $p>0$ ticks, take $k$ to be a sufficiently large
multiple of $p$. At time $4k$ the original word fits in $5k$ bits.
One tick later it is tiled and it stays tiled all the way back to itself.

## Why the high end cannot escape

Run ten copies of the scanner in sequence. For a single input bit, pass
each scanner’s output bit to the next scanner. The ten states left behind
determine how the next column will be read. Start with ten copies of C.
The [finite computation](https://github.com/smangano/numlogic/commit/85fa724)
finds 1,626 reachable lists of states. On the all-zero tail the largest
output from these lists is 3,770.

The [Lean proof](../lean/SmallMachine14247Growth.lean) needs only a set
containing the initial list, closed under both input bits, with output
less than $4096=2^{12}$ on zero from every member. A search builds a
candidate tree of state lists. The kernel checks the three conditions
on that tree, so the proof needs no assumption that the search was correct
or found a smallest set.

After $n$ input columns, all remaining bits are zero. Whatever happened
in those columns, the remaining output fits in 12 bits. Hence

$$x<2^n\quad\Longrightarrow\quad G^{10}(x)<2^{n+12}.$$

Apply this $2n$ times. At time $20n$ the word fits in $n+24n=25n$ bits.
This is exactly the hypothesis of `close` with $k=5n$. The whole word is
tiled by time $20n+1$.

## A four-bit example

The sharper guess that the input width bounds the entry time fails for 9.

```text
9 → 63 → 21 → 119 → 61 → 239 → 933 → 487 → 189 → 239
                          ↑                       │
                          └───────────────────────┘
```

At tick four the word is $61=29+32\cdot1$. The low tile is ready.
The suffix 1 needs another tick to become 7. At tick five there are two
independent tiles.

| Tick | Value | Low five cells | Next five cells |
| ---: | ---: | --- | --- |
| 5 | 239 | `11110` | `11100` |
| 6 | 933 | `10100` | `10111` |
| 7 | 487 | `11100` | `11110` |
| 8 | 189 | `10111` | `10100` |
| 9 | 239 | `11110` | `11100` |

## Why 14247 itself needs a different proof

The [scanner identities](../lean/SmallMachine14247Oscillator.lean) also give
$F(2y+1)=G(y)$ and $F(4y)=F(4y+2)=1+2G(y)$ for the original tick.
Its deletion can split a tile on the next step. Lean verifies a small example in `deletion_example`.
The input 14 is a low zero followed by the tile 7, but $F(14)=1+2G(3)=3$ is untiled.
The independent low blocks needed by this induction need not persist.
A [separate 21-tick argument](14247-termination.md) now proves that every
orbit of $F$ reaches one of two cycles.

## Verification

Run from the repository root with the pinned Lean toolchain.

```sh
lake build --wfail SmallMachine14247Periodic
lake env leanchecker -v SmallMachine14247Oscillator SmallMachine14247Growth SmallMachine14247Periodic
lake env lean --stdin <<'LEAN'
import SmallMachine14247Periodic
open SmallMachine14247
#print axioms ten_bound
#print axioms close
#print axioms periodic_iff_tiled
#print axioms period_four_after
#print axioms no_short_after
#print axioms eventually_periodic
#print axioms transient_example
#print axioms deletion_example
LEAN
```

All three modules passed kernel replay. The 42 public theorems use only
subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite checks
use `decide +kernel`. Neither the Python computation nor the search for
a closed tree supplies an axiom.
