# Bounding orbits by weighted word costs

A machine can add a wire while reducing the cost of its word. For table
2457, charge two for a zero and one for a one, stopping at the highest one.
Then $P(F(x))\le P(x)$ whenever $x\ge 2$. For instance, $10_2$ goes to
$111_2$, and both words cost three. Since each wire costs at least one,
a bound on cost gives a bound on width.

## The certificate

Read the bits of a finite word from low to high. Each bit incurs a positive
integer charge that can depend on the preceding bits. A final nonnegative
charge may depend on the last window. In the [Python tables](../claude/machines/cost.py)
a window has $m=2^h$ possible values. The oldest bit is the most significant
one in the window index. For each bit $b$ form $v=2s+b$ from history $s$,
charge the entry at $v\bmod m$, then retain $v$ if $v<m$ and $m+(v\bmod m)$
otherwise. The usual initial history $m$ supplies zero padding. Starting at
one instead places a sentinel before the word and allows a special charge
at the first complete window, where $m\le v<2m$. The final charge uses
$s\bmod m$.

For fixed $j,k,n$ with $k>0$, the claim is

$$
P(F^k(y))\le P(y)
\qquad\text{for } y=F^j(x)\ge 2^{k+n}.
$$

For 1710 take $j=0,k=2,n=0$ and charge three for zeros and one for ones.
For 1617 take $j=1,k=2,n=0$ and charge $6,1,1,2$ for the windows
$00,01,10,11$ in reading order. Add one when the final bit is one.
The restriction to values in the image matters. It permits the proof
to use bits from an earlier tick.

After the first $j+k$ input bits the two iterates have the forms

$$
y=p+2^k A(u),\qquad F^k(y)=B(A(u)).
$$

Here $u$ is the unread input, $p$ is a word of length $k$, and $A,B$ are
stacks of $j,k$ scans in known states. The price of $p$ supplies an initial
credit. Each row records the two stacks, two cost histories, a countdown
and a credit $D$. Its assertion is that the remaining output costs at most
the remaining input cost plus $D$ whenever $A(u)$ is at least two to the
power of the countdown.

* For each possible next bit of $u$, let $a,b$ be the bits emitted by
  the first and second stacks. If the charges are $c_a,c_b$, the successor
  must satisfy $D'+c_b\le D+c_a$. Decrease the countdown to a minimum of zero.
  Padding a finished output with a zero must never lower its cost.
* When the countdown reaches zero and $A(u)=1$, compare the costs of
  $B(1)$ and $1$ directly. A checked set of first-stack states with
  nonzero output on **every** finite input can rule out some last-wire
  cases. Membership requires nonzero output on zero input and closure
  under transitions emitting zero.

Induction on $A(u)$ proves the row assertions. Checking all low input words
establishes the displayed bound. For the finitely many $y$ below the cutoff,
$P(F^k(y))$ has a finite maximum. Together with the first $j+k$ orbit costs
this bounds every later cost by induction. Only finitely many binary words
fit that bound, so the orbit repeats.

## Verification

[SmallMachineCost.lean](../lean/SmallMachineCost.lean) proves the criterion.
[SmallMachineCostCases.lean](../lean/SmallMachineCostCases.lean) checks the
witnesses with Lean's kernel. The weights were found by solving linear
inequalities on the scan graph. Regeneration uses the stored weights and
computes the minimum credit over paths to each row. It requires only
standard Python. After building the imported Lean modules, run

```sh
python3 claude/machines/cost.py --lean > lean/SmallMachineCostCases.lean
LEAN_PATH=. lean -o SmallMachineCost.olean SmallMachineCost.lean
LEAN_PATH=. lean -o SmallMachineCostCases.olean SmallMachineCostCases.lean
```
