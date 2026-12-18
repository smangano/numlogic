# Nine pairs suffice at every switch width, and sometimes eight fail

In the [low pair graph](switch-zero.md) at every width $k\ge5$ there is
a closed walk of **at most nine pairs** with positive weight. This is
[proved in Lean](../lean/SmallMachineLoopCover.lean). At every such width except six,
Lean also verifies at least two thirds of the tick inputs are odd on the
chosen walk, giving average weight at least $1/3$ per pair.
An exact computer-assisted lower bound below shows that nine is optimal. The first width needing nine
is $1{,}744{,}190{,}793$.

The starting point may depend on $k$. The result settles the finite-cover
question in [Claude's loop investigation](switch-loops.md). It leaves open
whether zero and some positive loop can reach each other. Positive loops
outside the component of zero exist, so this qualification matters.

## Example

Put $Q=2^k$. A tick at $x$ with control $a$ goes to
$(T(x)+aQ/2)\bmod Q$, where $T$ halves an even input and sends odd $x$
to $(3x+1)/2$. Only the first tick of a pair has a choice. It must use
$a=1$ if $x$ is odd and $3x+1\ge2Q$. The weight of a pair is the number
of odd inputs minus one.

At $k=5$, start at 9 and take controls 0 and 1 on successive pairs.

| Pair | Start | Control | Middle | End | Weight |
|---|---:|---:|---:|---:|---:|
| 1 | 9 | 0 | 14 | 7 | 0 |
| 2 | 7 | 1 | 27 | 9 | +1 |

The parity word is 1011. As a rational orbit under ordinary shortcut
Collatz, this word starts at $-29/11$. Reducing that fraction modulo 32
gives 9 because $11\cdot9+29=4\cdot32$. This observation suggests how
to find loops uniformly.

## Why finitely many tests prove the upper bound

For a candidate rational start $-b/d$ with $d$ odd, choose $h$ such that
$hQ\equiv b\pmod d$. At fixed $Q\bmod 2d$ the start
$x=(hQ-b)/d$ changes by $2h$ when $Q$ rises by $2d$. Each row of the
[certificate table](../lean/SmallMachineLoopData.lean) uses

$$Q=Q_0+2d n,\qquad x=x_0+2h n,\qquad n\ge0.$$

For example, at $k\equiv 1\pmod{10}$ the word 1011 works with $h=9$,
$d=11$ and controls 1, 0 at large widths. Here $2^{10}\equiv1\pmod{11}$
fixes the required residue of $Q$ modulo 22.

The [Lean checker](../lean/SmallMachineLoopCheck.lean) verifies both coefficients
of the doubled tick equation, including the number of times the tick wraps
around the modulus. It checks the range, fixed parity and first-tick guard
for every $n$ by linear inequalities. It also checks the return to the
starting row and the surplus of odd ticks. Thus the proof uses no assumption
about which rational candidates ought to work.

The [33 words](../claude/machines/switch_cover.txt) give 39 progressions
with periods dividing 360. Their width classes cover all 360 residues.
Lean verifies this and proves that each eligible $2^k$ at $k\ge27$
is in the corresponding progression of moduli. Direct witnesses handle
$5\le k<27$. The source table records $k$ modulo the period. The generated
table records $k-1$ because we factor out a 2 before reducing the exponent.

## Why eight sometimes fail

This part is a paper argument with [exhaustive integer checks](../claude/machines/switch_tight.py).
Every closed walk, including one with repeated vertices, has a parity word.
At tick $i$ write $p_i=x_i\bmod 2$ and let $a_i$ be its control. Then

$$2x_{i+1}=3^{p_i}x_i+p_i+(a_i-2z_i)Q$$

for some integer $z_i$. Compose around the word, starting at each tick in
turn. With $n$ pairs and $s$ odd inputs this gives
$(4^n-3^s)x_i\equiv B_i\pmod Q$, where $B_i$ is the ordinary affine
constant for the rotation starting at $i$. Let $D=|4^n-3^s|$ and give
$B_i$ the sign of $4^n-3^s$ to obtain $b_i$. Since $D$ is odd, there is
only one possible $x_i$ in range. Write $D x_i=h_i Q+b_i$.

Rotating by one tick gives $2b_{i+1}=3^{p_i}b_i+p_iD$. Substitution
forces $a_i=h_i\bmod2$. Conversely this bit makes the tick equation hold
for some integer $z_i$, since $Q$ is invertible modulo $D$ and $D$ is odd.
The parities agree because $x_i\equiv b_i\equiv p_i\pmod2$.
It remains to check that controls on second ticks vanish and that controls
on first ticks satisfy the guard.

Once $Q>3|b_i|+D$, compute $h_i\equiv-b_i Q^{-1}\pmod D$ using
$[0,D)$ for positive $b_i$ and $(0,D]$ for negative $b_i$. The guard at
an odd input is set precisely when $3h_i>2D$, since $3$ does not divide
$D$ and the constant $3b_i+D$ cannot reverse the sign.
These tests depend only on $2^k\bmod D$ and never require constructing
a billion-bit modulus.

At every width in the progression

$$k=1{,}744{,}190{,}793+219480557231559275417808096352209660949200\,t,
\qquad t\ge0,$$

the script checks the modular period and rejects **all 34,902** positive
words of one through eight pairs. It also verifies the nine-pair witness
001011111010110111. The optional search checks smaller widths by grouping
successful words by period and lifting the uncovered classes in increasing
order. The lower bound itself uses no minimality assumption.

## Reproduce

Run these from the repository root.

```sh
python3 -B claude/machines/audit_cover.py
python3 -B claude/machines/switch_tight.py --search
```

The first reconstructs the Lean data and checks the upper bound and its
axioms in a clean build. The second checks sharpness and finds the first
exception to eight. For the open question of positive returns, see the
[exact split into two reachability requirements](switch-close.md).
