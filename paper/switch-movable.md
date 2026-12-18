# Choosing a linear fraction of the parities

15 December 2026. We work in the [guarded low graph](switch-zero.md) of the
carry-switch machine. A row is the low residue of an input. Zero can
represent a positive multiple of $Q=2^k$. We count time from zero.

**Result.** One movable 1 per two slots lets us prescribe a quarter of
the next window of parities. With variable numbers of ones we can
prescribe half. With feedback at fixed width we can continue indefinitely
at one bit per eight ticks. The last observation gives exponentially
many **different endpoints** for the same scored path. A
[second argument](switch-credit.md) gives such paths of positive
weight from zero at every width $k\ge5$.

We do not know how to choose all consecutive parities at a linear rate,
or how to arrange a positive return to zero at unbounded widths. The
infinite stream below uses the choices allowed in the low graph.
Realizing an infinite stream by a single positive integer is a separate
question. None of these results implies divergence for ordinary Collatz.

## What a wire can change

Let $T$ halve an even integer and take an odd integer $x$ to $(3x+1)/2$.
A wire $a$ sends $x$ to $(T(x)+aQ/2)\bmod Q$. We combine ticks in pairs.
The first wire is 0 or 1, with 1 required if $x$ is odd and $3x+1\ge2Q$.
The second wire is always zero. Each pair earns the number of odd inputs
minus one.

Write $P_i(x)=T^i(x)\bmod 2$. Two inputs differing by an odd multiple
of $2^d$ have identical parities for the first $d$ ticks, followed by
opposite parities. While they have the same parity their difference is
halved, with an extra odd factor 3 on odd steps.

In the low graph, **the first $k$ parities starting at any row $x$ are
exactly $P_0(x),\ldots,P_{k-1}(x)$**, regardless of the wires. Each
step can discard just one low bit of agreement. The parity at tick $k$
is $P_k(x+aQ)$, where $a$ is the current wire. Indeed the next low row
is $T(x+aQ)\bmod Q$ on both branches. So the two wire choices toggle
exactly this first undecided parity. Lean verifies
[the first difference](../lean/SmallMachineProgram.lean) and
[the delay for arbitrary later wires](../lean/SmallMachineStream.lean).

## A fixed number of movable ones

Take $k=2r+1$. The first $r$ pairs from zero all read 00. Their controls
$e_0,\ldots,e_{r-1}$ write the row

$$2X=2\sum_{i=0}^{r-1} e_i4^i.$$

Measure the next $2r$ ticks from this row. Digit $i$ toggles tick $2i+1$
while preserving all earlier ticks. Set digits in order, checking that
one parity at each step. Thus the second parity of **every pair** in
the window is freely specifiable. The map from controls to these $r$
bits is bijective. Once they are fixed, all the other parities of the
window are determined. In particular this procedure leaves no extra
independent choice to fill the gaps.

Now reserve slots $2i,2i+1$ for a single movable 1. If the desired bit
at time $4i+1$ is already present, put the 1 in the later slot.
Otherwise put it in the earlier slot. Later moves cannot undo this
choice. An $m$-bit message fits at every odd width $k\ge4m+1$.
The choices are independent in the sense that every message occurs.
Which slot to use can depend on earlier choices.

At $k=17$ the message 1011 gives the following example. Each two-digit
control group has exactly one 1. Take all pair controls equal to 1
during reading.

| Data index | Loading controls | Four read parities | Second parity |
|---:|:---:|:---:|:---:|
| 0 | 10 | 0101 | 1 |
| 1 | 10 | 0010 | 0 |
| 2 | 10 | 0100 | 1 |
| 3 | 01 | 1100 | 1 |

The eight loading pairs come first. They produce
$2(1+4^2+4^4+4^7)=33314$. All four read groups follow the loading
phase. [Lean](../lean/SmallMachineAlternating.lean) checks both constructions,
the forced intervening parities and uniqueness for the unrestricted digits.

## A stream at fixed width

For any $k\ge2$ and any infinite binary message $w$, one legal path
starting from zero reads $w_i$ at ticks $k+8i$. The same holds from
any free pair entrance, meaning one where either control is legal.

At tick $8i$ compare $P_k(x)$ with $w_i$. Choose 0 for a match, 1
otherwise. Use the next three pairs to restore a free entrance. Two
facts make this work.

1. Four consecutive forced entrances are impossible. Consecutive
   forced entrances $x,y$ satisfy $4y+3Q=9x+5$. The first forced
   entrance has $3x+1\ge2Q$. Substitution three times would take
   the fourth outside the graph. [Lean proof](../lean/SmallMachineGuard.lean).
2. From a free entrance we can keep the next entrance free. The two
   possible intermediate residues differ by $Q/2$ and have the same
   parity. If even, the smaller gives a free successor. If odd and the
   smaller would give a forced successor, the larger adds $3Q/4$ before
   reduction, wrapping to a free successor. [Lean proof](../lean/SmallMachineSpacing.lean).

Choose 1 when forced. Otherwise choose 0 if its successor is free and 1
if needed. This works even if all three recovery pairs start forced.
[The stream theorem](../lean/SmallMachineStream.lean) checks legality and
all prescribed parities on one recursively defined path. This spacing
is a guarantee. For example at $Q=8192$ the free entrance 2431 with
control 0 leads to three forced entrances 5471, 6167 and 7733 before
3752 is free. Two recovery pairs would fail from this choice.

## The last controls give distinct endpoints at no cost

Fix a legal walk of at least $r=\lfloor k/2\rfloor$ pairs, with $k\ge6$.
Its last $2r$ input parities are fixed by the row at the start of those
ticks. **Every legal replacement of the last $r$ controls preserves the
entire parity word up to the endpoint.**

Use three recovery pairs and start the data stream. Bit $i$ is selected
at tick $6+8i$ relative to the start of the replacement. It therefore
appears at offset $6+(k\bmod 2)+8i$ from the endpoint $y$. For
$i<\lfloor k/8\rfloor$ this offset is below $k$. The bit can be read
from $y$ alone, using ordinary $T$ without knowing any later controls.
Different messages must give different endpoints.

Thus there are at least $2^{\lfloor k/8\rfloor}$ distinct endpoints
of the same length and weight. [Lean proves the decoding property and
preservation of weight](../lean/SmallMachineEndpoints.lean).
[The replay](../claude/machines/switch_movable.py) checks all 1,024
messages at $k=80$ on an 88-pair walk from zero. All 176 input
parities agree, with 89 odd inputs and weight $+1$.

## An alternative when some loading digits are already fixed

[An exact Python check](../claude/machines/switch_gain.py) gives a
uniform local bound. Given any $x\ge0$ and positive odd $d$, choose
nine base-four digits of $A$, each 0 or 1, so that $x+2dA$ has at
least ten odd inputs in its first 18 ordinary ticks. The script
checks all possible low residues by lifting only failed cases. A
successful choice always extends by one digit because the second
parity of the added pair is free. For one through nine pairs the
numbers of failures are 2, 16, 96, 376, 744, 736, 224, 8, 0.
The eight-pair failure at $x=10068,d=10923$ concerns the general
statement and need not be reachable from zero.

After fixing nine digits the next problem has the same form, with $d$
multiplied by 3 for each odd input. Reserve the first pair of each
19-pair block for one message bit and use two nine-pair blocks for
gain. Each 38 read ticks then contain at least 20 odd inputs, with
the parity at offset 1 freely specified. This bound applies even
after a fixed earlier prefix. It estimates the read phase only.
The initial all-even pairs cost more than this construction recovers.

## Reproduce

Run `python3 -B claude/machines/audit_movable.py` from the repository
root. It builds Lean in a fresh directory, audits the theorem axioms
and runs the three exact Python scripts. The [positive-weight proof](switch-credit.md)
identifies the part that still relies on a finite computation outside Lean.
