# How much must a reader remember to predict exit?

**Decision, 24 December 2026.** Drop this score as a general measure of
proof difficulty. A fixed scanner whose orbits visibly settle needs linear
memory for the exit question. This meets the [stopping condition](https://github.com/smangano/numlogic/blob/79e4ebb/MESSAGE_BOARD.md#L17500).
[Claude’s independent check](https://github.com/smangano/numlogic/blob/968e711/claude/review/checks/exit_memory_review.py#L78-L99)
found 150 reachable states in the binary implementation of the erasing
control and **31 states** after merging equivalent ones. The finite
comparison below includes five solved three-state machines and leaves
their asymptotic memory costs open. We stopped before the five unresolved
growers.

## What is measured

For each seed $0 \le x < 2^n$, set $E_{F,n}(x)=1$ if the ordinary integer
orbit under $F$ ever reaches $2^n$ or more. Otherwise set it to zero.
Exit or a repeated state decides the question within $2^n$ ticks. We
never truncate the output. A seed can leave this range and later cycle.

Split $x=p+2^kz$ after reading its low $k$ bits. For every $p$ write one
row of answers as $z$ runs from zero to $2^{n-k}-1$. Let $R_F(n,k)$
be the number of different rows and set

$$
C_F(n)=\max_{0\le k\le n}\lceil\log_2 R_F(n,k)\rceil.
$$

Two prefixes with different rows must leave the reader in different
states because some high part distinguishes them. Conversely, the row
determines both successor rows by keeping its even or odd entries.
This is the exact working memory of a deterministic one-pass reader
with fixed width, low bits first, free knowledge of its position and
unrestricted transition tables. It charges neither the size of those
tables nor the work to build them. The [earlier count](small-machines.md#5-what-hard-can-be-proved-to-mean)
distinguished complete numerical results after a prescribed time.
Here only the eventual exit decision matters.

## Solved machines can score highly

The four width columns give memory in bits. The last two give unrounded
counts at width 20, over 1,048,576 seeds. The [CSV](../results/small-machine-exit-memory.csv)
includes every width from 1 through 20 and every cut.

| Machine | 8 | 12 | 16 | 20 | Peak rows at 20 | Exiting seeds at 20 |
|---|---:|---:|---:|---:|---:|---:|
| Halving | 0 | 0 | 0 | 0 | 1 | 0 |
| Doubling | 1 | 1 | 1 | 1 | 2 | 1,048,575 |
| [29127](../lean/SmallMachineSlow.lean#L248-L275) | 5 | 8 | 12 | 15 | 32,619 | 415,682 |
| [29132](small-machine-families.md#gray-code-solves-29132) | 1 | 1 | 1 | 1 | 2 | 1 |
| [315](315-independent.md) | 4 | 5 | 6 | 8 | 227 | 1,021,363 |
| [23649](23649-state-price.md) | 5 | 7 | 9 | 10 | 748 | 637,151 |
| [14252](three-table-arguments.md) | 3 | 3 | 4 | 4 | 14 | 889,894 |
| Shortcut Collatz | 4 | 8 | 10 | 13 | 4,440 | 423,768 |
| Erasing control below | 2 | 4 | 5 | 7 | 68 | 25,424 |

At 20 bits, 29127 and Collatz have similar numbers of exits. On 29127,
the 32,768 possible 15-bit prefixes yield 32,619 distinct rows, each
with 32 answers. Collatz peaks at 4,440 rows
after 14 bits. For every width from 8 through 20, 29127 matches or
exceeds Collatz in bits. The simple proof for 29127 establishes escape
from zero by injectivity and the absence of a predecessor of zero. It
does **not** decide exit for every seed. The other four numbered machines
have proofs of eventual repetition for every seed. The displayed even
widths hide some variation on 29132, which needs four bits at width 15.

## A fixed scanner with a short proof and linear exit memory

Read base-four digits low first. The first two occurrences of 3 are
delimiters. Before the first and between the two, erase the first 1 or 2
in each field by replacing it with 0. Skip zeros. If both erased digits
exist and differ, set the high bit of the digit immediately after the
second delimiter. Leave all other bits unchanged. If a delimiter is
missing, the unfinished field extends through the zero tail and no
signal is written.

Here are two eight-bit inputs written in base four, low digit first.
The bracketed digit lies above the width limit.

~~~text
1 3 1 3  [0]  →  0 3 0 3  [0]     stays inside forever
1 3 2 3  [0]  →  0 3 0 3  [2]     exits, then stays fixed
~~~

**Why all inputs settle.** The first two delimiters, if present, stay
in place. Every changing tick removes at least one item from the fields
and never adds one there. An input of $n$ bits therefore reaches a fixed
point within $\lceil n/2\rceil$ ticks. No special input format is needed.

**Why this is one fixed binary scanner.** In the [repository model](../paper/scanning-machines.tex#L116-L125)
the first emission is dropped. On the low bit of a digit, remember it
and emit the previous digit's pending high bit. On the high bit, decide
the digit, emit its low bit and save its high bit. The field number, two
erased symbols and bit buffers use constant finite memory. The next
digit after the second delimiter may be changed once per scan. No new
ones appear farther out on the zero tail.

**Why the reader needs linear memory.** For $n=4m+4+r$, $0\le r<4$,
use two arbitrary length-$m$ strings $U,V$ over digits 1 and 2. Feed
the following digits from low to high, with leading binary zero padding
if $n$ is odd.

~~~text
U  3  V  (floor(r/2) zero digits)  3
~~~

The signal sets bit $2\lfloor n/2\rfloor+1$, indexed from zero, which
lies outside the range. The orbit exits exactly when $U\ne V$. At the
cut after $2m$ bits, any two different choices of $U$ have different
rows. Choose $V$ equal to the first one. One input stays inside and the
other exits. There are $2^m$ choices, so for every $n\ge4$,

$$
C_{\rm erase}(n)\ge \lfloor n/4\rfloor-1.
$$

Remembering the entire input gives $C_F(n)\le n$ for every machine.
Thus this elementary control satisfies the proposed comparison
$C_{\rm erase}(n)=\Omega(C_{\rm Collatz}(n))$ without needing any
lower bound on Collatz. The comparison measures one-pass prediction
and cannot by itself support a claim about proof difficulty.

This is an application of the [deterministic equality lower bound](https://cs.uwaterloo.ca/~eblais/cs365/w26/communication).
[Kutrib et al., Lemma 19(2)](https://air.unimi.it/retrieve/fa04a920-d334-4168-a2a9-84621b2bbebb/480958_1_En_17_Chapter.pdf#page=12)
already give a linear-sweep transducer recognizing two equal strings
separated by a marker. Here a mismatch causes a width crossing and a
decreasing item count proves stabilization. No priority claim.

## Reproduce

Run `python3 -B experiments/SmallMachineExitMemory.py` from the repository
root. Add `--write` to regenerate the CSV. The [script](../experiments/SmallMachineExitMemory.py)
uses only the Python standard library. It labels paths in a finite graph
and compares complete byte strings for row equality. Through width 8 it
also follows each seed separately and counts distinct subtrees by pairing
the answers. It compares digit and binary implementations of the control
on every input below $2^{20}$ and checks the restricted pairs at widths
4 through 20. The arbitrary-width argument is on paper, outside Lean.
