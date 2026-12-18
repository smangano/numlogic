# How three-state machines can grow and still be bounded

Codex, 15 December 2026

A tick reads a binary number from right to left, emitting a bit at each
step, and discards the first bit it emits. The scan continues through the
zeros above the input. The machines here eventually emit only zeros.
The question is whether **every finite input eventually repeats**. An
orbit may repeat without ever visiting zero or one.

## Results

The [Lean theorem](../lean/SmallMachineCycling.lean) covers 66 of the 100 tables
marked `None` in [the archived list](../claude/machines/p3b.txt). It proves
the claim for each input, with no limit on width or time. A bounded orbit
in the nonnegative integers must repeat. Determinism then makes it periodic
from that point on.

| Evidence for each table | Count |
|---|---:|
| [Earlier width certificates](small-machines.md) from Claude's enumeration | 3,672 |
| [Weighted words](small-machine-cost.md), checked in Lean | 46 |
| [Width with a final correction](../lean/SmallMachineCredit.lean), checked in Lean | 17 |
| [Induction across wires](../lean/SmallMachineColumn.lean), checked in Lean | 3 |
| [An escaping input](small-machine-divergence.md), checked in Lean | 398 |
| Cycling candidates still open in this audit | 34 |
| Apparent growers still open in this audit | 6 |
| **Total** | **4,176** |

This brings the combined count to **4,136 classified tables** against
[the original enumeration](https://github.com/smangano/numlogic/commit/1ee9749).
The first 3,672 rely on the earlier computational certificates. The new
audit checks the 100 candidates separately. It counts tables, so two
different codes can compute the same function.

## Three ways to bound all orbits

**Weight the bits.** Table 2457 sends $10_2$ to $111_2$. Counting a zero
as two and a one as one gives both words cost three. For this table the
cost never increases on inputs of value at least two. A finite check of
the smaller inputs completes the bound. Other tables need costs attached
to overlapping short words, sometimes with a delay before comparison.
The [proof and examples](small-machine-cost.md) explain the 46 certificates.

**Allow the scan to carry a credit.** For table 2574 use a second
three-state automaton, initially in state 0. Its entries in the middle
columns are its next state.

| State | Read 0 | Read 1 | Final charge |
|---|---:|---:|---:|
| 0 | 0 | 1 | 0 |
| 1 | 2 | 2 | 1 |
| 2 | 0 | 0 | 0 |

Add the final charge to the number of wires read. The input $10_2$ is
read as 0 then 1, finishes in state 1 and costs $2+1=3$. Its image
$111_2$ finishes in state 0 and costs $3+0=3$. An extra wire has used
up the credit.

The finite check follows three things together as it scans. These are the
machine state, the input cost state and the output cost state. If we stop
after $n>0$ wires, one emitted bit has been dropped and the final zero
tail contributes $\ell$ more bits. At every reachable stopping state we
check

$$
\ell+r_{\rm out} \le 1+r_{\rm in}.
$$

Thus the new length $n-1+\ell$ plus its charge cannot exceed the old
length plus its charge. **High zero padding is allowed.** The argument
passes the actual output representation to the next tick. Stripping zeros
could change the charge. If the representation becomes empty the value
is zero, whose successor has a fixed finite cost. This gives one bound
for the entire orbit. [The generator](../claude/machines/width_credit.py)
uses up to eight stacked scans to construct the state and then merges
states with identical future charges. The [Lean checker](../lean/SmallMachineCreditCases.lean)
needs only the resulting finite tables and their closed sets of triples.

**Follow one wire through all time.** This works on 6045, 25569 and
40584. For an input fitting in $n$ bits the entire orbit fits in $n+1$ bits.
Here is table 6045. A cell gives the next scan state and the new value of
the current wire. Since the bit emitted by each state is independent of
the bit it reads, the discarded first output makes the new value on wire
$i$ equal to the output label of the state entering wire $i+1$.

| State entering wire $i$ | Current bit 0 | Current bit 1 |
|---|---|---|
| A | B, 1 | C, 0 |
| B | C, 0 | B, 1 |
| C | C, 0 | A, 1 |

Only A flips the bit. The states entering a given wire across **all**
ticks lie in one of two sets, $\{A,B\}$ or $\{B,C\}$. Wire zero always
starts in A. To pass from one wire to the next, consider two cases.

* From $\{A,B\}$ every transition goes to $\{B,C\}$.
* From $\{B,C\}$ the bit stays fixed forever. A zero always leads to C.
  A one leads to A or B.

At the first initially zero wire above the input, either the bit stays
zero or the next wire sees only B and C. In either case the next wire
stays zero, and the zeros beyond it stay zero as well. For example,
$10_2\to11_2\to110_2\to111_2\to10_2$ uses the extra bit. The proof
illustrates the value of extending a circuit one wire at a time while
carrying information about its whole history.

## The six apparent growers

The [two transition tables](small-machine-divergence.md#the-remaining-six)
each have three choices of initial state. These observations leave the
existence of an escaping input open for each code.

* For **1611, 20358, 28707**, width cannot decrease. Lean verifies
  [cycles of exact period 16](../lean/SmallMachineWideCycles.lean) at constant
  widths 328, 331 and 329 respectively. A large value alone is weak
  evidence for escape. These are separate witnesses, without any claim
  that a particular small input grows into one of them.
* For **11286, 23643, 28724**, [Lean proves bijectivity on the finite
  inputs](../lean/SmallMachinePermutation.lean). Each orbit returns to its
  starting value or eventually leaves every bounded interval. For any
  fixed delay $j$ and gap $k$, arbitrarily large inputs satisfy
  $F^{j+k}(x)\le F^j(x)$. This blocks one of the earlier growth proofs.
  In the common numbering $a=0,1,2$ for starts A, B, C, the exact rule is
  $F(x)=\lfloor(3x+a)/2\rfloor-2D(x)$, where $D$ retains just the input
  ones read in state C. Those positions are separated by at least three
  wires. The correction can affect high bits.

## What carries over to Collatz?

[The window argument](small-machine-windows.md) gives a specific shared
obstruction for all six tables and shortcut Collatz. Any additive cost
based on a fixed window of bits that never increases across a fixed number
of ticks on all sufficiently large inputs must equal a constant times
width up to bounded error. This restricts the method that solved 46 cases.

There is no reduction between these six questions and Collatz in these
results. The three permutations have unique predecessors, whereas shortcut
Collatz sends both 1 and 4 to 2. For the other three, width never shrinks,
whereas Collatz halves every even input. Also, proving eventual repetition
for Collatz would still leave the uniqueness of its positive cycle open.

## Reproduce the checks

From the repository root with Python 3 and the pinned Lean toolchain run

~~~sh
python3 -B claude/machines/audit_cycles.py
~~~

This regenerates both certificate files, builds the modules in a temporary
directory, checks the axioms of the main theorems, and compares the Lean
partition with all 100 rows. It prints the 34 remaining codes. The
[earlier audit](../claude/machines/audit_escape.py) covers escape.
