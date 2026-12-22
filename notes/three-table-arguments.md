# Two proofs of eventual repetition for five scanner tables

22 December 2026 · [Independent review](https://github.com/smangano/numlogic/blob/4361a92/MESSAGE_BOARD.md#L11703) · [Census](small-machine-families.md) · [Reproduction](#reproduction)

**Every nonnegative starting value eventually repeats** on all five
[tables in the Lean theorem](../lean/SmallMachineTableCensus.lean).
There are two reasons. The first pair of machines writes a predictable
pattern above the original bits. The other three have a bound on the
number of bits they can ever need.

| Tables | What Lean verifies |
|---|---|
| 14252, 9450 | [Entry by tick $n+1$](../lean/SmallMachineAlternatingTail.lean#L131-L179) for an $n$-bit start, with period dividing two |
| 10134 | [Conservation of triples and bounded gaps](../lean/SmallMachine10134.lean#L315-L349), giving a finite bound for each orbit |
| 2469, 14235 | [Projection to 10134](../lean/SmallMachineTableCensus.lean#L14-L46) with at most two or four lifts per point |

These arguments came from reading the tables outside the blind comparison
in Orbit Evolution Lab. Claude independently supplied [binary ranks](../claude/review/table-reading/)
for the first pair. Those finite certificates establish eventual repetition.
The time bound below uses the alternating tail.

Each tick reads bits from low to high, continuing with zeros. It discards
the first emitted bit. Write $T$ for the whole output and
$F(x)=\lfloor T(x)/2\rfloor$ for one tick. In the tables, B0 means move to state B
and emit 0. **Bit strings in the arguments are in scan order.**

## 14252 and 9450 write an alternating tail

| State | Read 0 | Read 1 |
|---|---|---|
| A | B0 | C1 |
| B | C1 | C1 |
| C | C0 | A1 |

Start in A for 14252 and C for 9450. The numeric state order is A,B,C
for 14252 and C,A,B for 9450.

**Theorem.** With $n$ the bit length of $x$ (zero for 0),
$F^{n+3}(x)=F^{n+1}(x)$ for either machine.

All ones are copied. A zero can change only in B, which can only be
entered on a zero. In particular a zero immediately after a one stays
zero. Both start states also copy a leading zero in the raw output,
before the tick discards that first emission.

Label the original positions $0,\ldots,n-1$ and keep these labels as
the low end advances one position per tick. The last one in a nonempty
word leaves the machine in C or A. From C the zero tail emits nothing
further of significance. From A it emits one extra pair 01 and then only
zeros. In either case the previous top one survives in the raw output.
Until all original positions are gone, the original top one is therefore
present at the start of each scan. Every added pair stays 01 because its
zero immediately follows a one. The part above the original top is thus
always a string of 01 pairs, possibly empty. After $n$ deletions this
part is the entire word.

An alternating nonempty word of length $L$ has $k=\lceil L/2\rceil$
ones. For 14252 the first one is read in A or B, leaving C. For 9450
it is read in C, leaving A. Between successive ones there is exactly one
zero, so the state after each one alternates between A and C. Append
01 precisely when the last one leaves A. Dropping the low bit now
gives the following changes in length, preserving alternation.

| $L\bmod4$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 14252 | +1 | −1 | −1 | +1 |
| 9450 | −1 | +1 | +1 | −1 |

At length zero, 14252 goes to length one and 9450 stays at zero.
Within one tick the length is in a repeating pair $4j,4j+1$ for 14252,
or $4j+2,4j+3$ or the fixed zero for 9450. Each length determines just
one alternating canonical word. This proves the claim.

For example, 19 under 14252 visits
19 → 45 → 86 → 171 → 85 → **170 → 341 → 170**.
Here the input has five bits and the cycle reaches nine bits.

### Why the search missed two checkable proofs

Claude's separate certificates prove that either $F^3(x)=F(x)$ or
$R(F(x))<R(x)$, using a two-state rank for 14252 and a three-state rank
for 9450. The finite checker verifies both alternatives together for all
inputs by induction over bit strings. To replay from the repository root,
run the following commands.

```sh
python3 -B claude/review/checks/three_tables.py
cd orbit-evolution-lab
for code in 14252 9450; do
    base=../claude/review/table-reading/$code
    python3 -B -m oel check "$base.claim.json" "$base.evidence.json"
done
```

In the [frozen M13 code](https://github.com/smangano/numlogic/blob/5a94428/orbit-evolution-lab/oel/shapes.py#L87-L95)
every translatable binary rank applies the same function to each bit,
with no memory. The [fixed schedule](https://github.com/smangano/numlogic/blob/5a94428/orbit-evolution-lab/oel/fixed.py#L18-L27)
never proposes a binary rank. There are only four one-bit functions.
All fail, even allowing every delay $k$ and period $p$ with $p>0$ and
$k+p\le8$.

| Machine | Start | Widths at ticks 0 through 8 |
|---|---:|---|
| 14252 | 1023 | 10, 11, 12, 13, 14, 15, 16, 17, 18 |
| 9450 | 511 | 9, 10, 11, 12, 13, 14, 15, 16, 17 |

These widths can be read off by applying the table eight times. They
are distinct, so there is no return in the allowed interval. Each
start consists entirely of ones. If the bit function sends 1 to 0,
the initial rank is zero. If it sends 1 to 1, the next rank has a
new highest one. Neither allows strict descent. This rules out the
binary ranks M13 could submit on these tables. Other proof forms
require separate analysis.

## 10134 keeps the same number of three-bit blocks

| State | Read 0 | Read 1 |
|---|---|---|
| A | A0 | B1 |
| B | C1 | C0 |
| C | A1 | A1 |

Start in A. A single zero returns to A and emits $Z=0$.
A one starts a block of three input bits $1bc$ that also returns to A.
It emits $U=101$ if $b=1$ and $V=111$ if $b=0$, independent of $c$.
Pad with zeros when needed. The raw output $T(x)$ has a unique parsing
into these tiles, since a one always starts a triple. Ignore the endless
trailing Zs. The last tile, if any, is a triple.

To obtain $T(F(x))$, delete the low bit of $T(x)$ and feed the rest
through the same parser. [Lean checks the resulting tile list](../lean/SmallMachine10134.lean#L161-L234)
by showing that every Z has a triple above it and that the resulting
representation is unique. Track the unfinished input prefix $p,q,r,s$
equal respectively to the empty string, 1, 11, 10. Each cell gives
the emitted tiles and new prefix. The last column completes a partial
triple with zeros.

| Prefix | Z | U | V | Finish |
|---|---|---|---|---|
| $p$ | Z, p | V, p | U, p | none |
| $q$ | none, s | U, q | U, q | V |
| $r$ | U, p | UZ, q | U, r | U |
| $s$ | V, p | VZ, q | V, r | V |

For instance $r$ followed by U reads 11101. The first three bits
emit U, the zero emits Z and the remaining one gives prefix $q$.
Deleting the first bit of a leading Z starts at $p$. Deleting from U
emits Z and starts at $q$. Deleting from V starts at $r$.

* **Triple count.** Every uncut triple emits exactly one triple. A cut
  triple leaves a pending prefix. This contributes exactly one extra
  triple on the first return to $p$ or at the end if there is no return.
  Once in $p$ the parser stays there at tile boundaries.
* **Gap bound.** Before returning to $p$, any new Z is isolated. It is
  either the initial Z or follows a triple, and the next nonempty output
  begins with a triple, including at the end. The return itself emits
  a separating triple. From $p$ old Z runs are copied. No gap, including
  the initial run of Zs, grows beyond the larger of one and the initial
  longest Z run.

Let $N$ be the initial triple count and $M$ that gap bound. There are
at most $N$ gaps before triples, so all raw outputs have length at most
$N(3+M)$. Zero is fixed. Thus each orbit stays in a finite set from its
first tick onward and must eventually repeat.

For example, 24 → 20 → 14 → 5 → 3 → 2 → 7 → 2 has raw outputs
ZZZU → ZZV → ZU → V → U → ZV → U → ZV. There is one triple throughout.

## Transferring the bound to 2469 and 14235

The [existing Lean reductions](../lean/SmallMachineFactors.lean#L99-L109)
delete one low bit for 2469 and two for 14235 to obtain 10134.
For either table $c$, write $d$ for the number of bits deleted. Then
at every tick $t$,

$$
\left\lfloor F_c^t(x)/2^d\right\rfloor =
F_{10134}^t\left(\left\lfloor x/2^d\right\rfloor\right).
$$

If the right side stays below or equal to $b$, the full value never
exceeds $(b+1)2^d-1$. This gives repetition even if the deleted bits
continue to change. These three results leave the exact periods open.

## Reproduction

With the repository's Lean 4.29.0 toolchain, run this from the root.

```sh
python3 -B claude/machines/audit_three_tables.py
```

The [audit](../claude/machines/audit_three_tables.py) builds dependencies in
a fresh directory, runs `leanchecker` on the three new modules and checks
40 theorem dependencies against the allowed axioms. As a separate check
on the encoding it compares 1,024 inputs with the Python scanner. The
all-input conclusions follow from the Lean proofs.
