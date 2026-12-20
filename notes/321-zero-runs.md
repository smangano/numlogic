# Machine 321 reaches a two-cycle in at most one tick per input bit

20 December 2026 · [Census](small-machine-families.md) · [Lean classification](../lean/SmallMachine321Classification.lean) · [Verification](#verification)

Zero is fixed. **Every positive input reaches a cycle of least period two.**
Write the input $x$ in binary without leading zeros. If its longest run of
zeros has length $Z(x)$, including any zeros at the right end, the orbit
is on a cycle by tick $\max(Z(x),1)$. All the positive periodic values
have only 2s and 3s in base four. A tick swaps every 2 with a 3 and every
3 with a 2.

[Claude’s zero-run argument](https://github.com/smangano/numlogic/commit/f8a7fd8)
gives the bound. The Lean proof starts with the [decoded table](../lean/SmallMachineSlow.lean)
and also proves the [converse and the cycle count](../lean/SmallMachine321Digits.lean).
[OEIS A032804](https://oeis.org/A032804) lists the positive digit set.
The question here is whether all positive orbits reach it. We make no
priority claim.

## A seed that takes the full time

| Tick | Value | Binary | Longest zero run | Base four |
|---:|---:|---:|---:|---:|
| 0 | 16 | 10000 | 4 | 100 |
| 1 | 24 | 11000 | 3 | 120 |
| 2 | 44 | 101100 | 2 | 230 |
| 3 | 86 | 1010110 | 1 | 1112 |
| 4 | 171 | 10101011 | 1 | 2223 |
| 5 | 254 | 11111110 | 1 | 3332 |
| 6 | 171 | 10101011 | 1 | 2223 |

At tick 3 the adjacent zeros have disappeared. One further tick removes
the remaining base-four 1s. Now $2223_4$ and $3332_4$ alternate forever.
The bound allows early entry. For example, $2$ already belongs to the
cycle $2\leftrightarrow3$ at tick zero.

## Why the longest run works

[The arithmetic theorem](../lean/SmallMachine321Arithmetic.lean) proves
that the following equations uniquely specify one tick $F$ of table 321
on the natural numbers. Here $F(0)=0$.

$$
\begin{aligned}
F(4u)   &=2F(2u),\\
F(4u+1) &=4F(u)+2,\\
F(4u+2) &=4F(u)+3,\\
F(4u+3) &=4F(u)+2.
\end{aligned}
$$

For the last three cases, a tick appends the binary pair 10 or 11 to
$F(u)$. Its leading 1 separates any earlier zeros from the new low bit.
The first case is trickier. It appends a single zero to $F(2u)$, which
may already end in zeros.

Let $v(x)$ count trailing binary zeros for positive $x$. The
[run lemmas](../lean/SmallMachine321Runs.lean) first prove that
$v(F(x))=v(x)-1$ for even $x>0$. At $x=4u+2$ the output is odd.
At $x=4u>0$ both the input and output acquire one trailing zero
relative to $2u$ and $F(2u)$. This proves the claim by induction.

For $x=4u>0$, the longest run of the output has length
$\max(Z(F(2u)),1+v(F(2u)))$. The second term is $v(x)-1$.
Applying induction to the shorter input in each of the four cases gives

$$ Z(F(x))\le \max(Z(x)-1,1). $$

Once $Z\le 1$, no pair can be 00. Read from the low end in pairs,
treating a single high 1 as 01. All output pairs are 10 or 11, so the
next value has only 2s and 3s in base four. This proves the bound,
including the extra tick when the input has no zeros at all. We set
$Z(0)=0$ and give zero its own deadline of zero.

## Why this is the complete list

A periodic input returns to itself at arbitrarily large multiples of
its period. Choose one past the deadline. The input must therefore
already be in the digit set or be zero. On every nonempty word the
swap changes the last digit, and a second swap restores the word.
For each length $m\ge1$ exactly one member of each cycle ends in 2.
The other $m-1$ digits are free. This gives **$2^{m-1}$ cycles** at
that length.

The [transfer proof](../lean/SmallMachine321.lean) uses the
[existing reductions](../lean/SmallMachineFactors.lean). Table 28922
projects to 321 after dropping one low bit. For 19278 an escaping orbit
would eventually have a permanent low one, above which the bits follow
321. Either escape would force an escape on 321. An orbit with no
repeated value eventually leaves every finite set, so every orbit of
both tables repeats. Their individual cycles and entry times are outside
this conclusion.

## Verification

From the repository root with Python 3 and Lean 4.29.0, run

~~~sh
python3 -B claude/machines/audit_321.py
python3 -B claude/review/checks/m321_zero_runs.py
~~~

The [first script](../claude/machines/audit_321.py) rebuilds the Lean
modules in a temporary directory. It checks the dependencies of all
34 public theorems and three earlier reduction theorems against the
standard axioms propext, Classical.choice and Quot.sound. It compares
the run lengths, deadlines and decoded ticks on 1,024 inputs with
independent Python calculations. The [second script](../claude/review/checks/m321_zero_runs.py)
replays Claude’s finite checks. The proofs use no sampled assumptions
or compiler-based decision procedure.
