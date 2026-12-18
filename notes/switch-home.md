# Which starts still need a route home?

Fix a switch width $k\ge5$ and write $Q=2^k$. The vertices of the
[low pair graph](switch-zero.md) are the integers from 0 through $Q-1$.
A pair has weight equal to its two input parities added together, minus
one. There are three different results here.

| Question | Result | Evidence |
|---|---|---|
| Which starts suffice to test whether everyone reaches zero? | At most $3\cdot 2^{\lfloor k/2\rfloor}$ specified starts at every width | [Lean](../lean/SmallMachineHome.lean) |
| Does every start reach zero, ignoring cost? | Yes at widths 5 through 47 | Lean reduction and [exact finite computation](../claude/machines/switch_home.cpp) |
| Can the original positive endpoints finish with arbitrarily high credit at the first return? | Yes at widths 5 through 47 | [Lean certificates](../lean/SmallMachineOriginal.lean) with [Python comparison](../claude/machines/audit_home.py) to the original generator |

These are results for the carry switch. Ordinary Collatz convergence and
the all-width return problem remain open.

## Example of a first return

At width six, the [original program](../claude/machines/switch_credit.py)
reaches residue 5 with credit 1. The following controls read left to right,
one per pair.

| From | Controls | To | Change in credit |
|---:|---|---:|---:|
| 5 | 01000 | 8 | −1 |
| 8 | 11100000 | 8 | +1 |
| 8 | 1000011 | 0 | −1 |

Take the middle row $n$ times. No pair ends at zero until the final pair
of the last row. The final credit is $n-1$. Two laps suffice for a positive
finish. More laps can beat any fixed target. The balance already reaches
zero on the way to 8, so this example illustrates the difference between
a positive finish and protecting the balance throughout.

[SmallMachineFirst](../lean/SmallMachineFirst.lean) proves the general rule.
Its walk type requires every edge to start at a nonzero vertex. If the
two connecting paths have weights $u,v$, credit starts at $c$, and a lap
gains $g>0$, the first arrival has credit $c+u+ng+v$. At width 46 the
certificate has $c=1$, $u=-10$, $g=1$, $v=-1$ and eleven laps give +1.
The [earlier obstruction](switch-close.md) to keeping a nonnegative running
balance at certain widths still applies.

Lean checks the explicit open words, all controls and guards on the
three legs, closure and the quantifier over every target credit. The
Python audit compares each initial word to `program(k)` with no controls
replaced, then replays every leg. Each chosen lap uses at most nine pairs.
These finite connections go beyond the [uniform nine-pair theorem](switch-nine.md),
which alone supplies no way to enter or leave a loop.

## Why a much smaller set suffices at every width

Write $P_i(x)$ for the parity after $i$ ordinary shortcut steps from $x$,
starting at $i=0$. These are trajectory parities, distinct from the
ordinary binary digits of $x$. Let $r=\lfloor k/2\rfloor$.

| Width | Restricted offsets in the first $k$ parities | Remaining free offsets |
|---|---|---|
| $2r$ | At offsets $0,2,4,\ldots,2r-2$ allow only 00…, 10…, 110… | $1,3,\ldots,2r-1$ |
| $2r+1$ | At offsets $0,1,3,5,\ldots,2r-1$ allow only 00…, 10…, 110… | $2,4,\ldots,2r$ |

Every vertex can reach some vertex in this table. Consequently every
vertex reaches zero if and only if every vertex in the table does.
The implication uses no assumption on the cost of a path.

Here is the proof idea. Fix a start and consider all vertices reachable
from it. This is a nonempty set closed under legal steps. Within the set,
choose a vertex minimizing the number of ones in a particular window.

* At even width use the $r$ parities at even offsets.
* At odd width use the forced-control flag $G(x)$ followed by the $r$
  parities at odd offsets. The flag is one if $x$ is odd and $3x+1\ge2Q$.

The window shifts one position per pair. When free, the control can
set the newly exposed parity to zero. At even width a minimum beginning
with 1 must be forced, or a step would lower the minimum. At odd width
the new flag can be at most the departing middle parity. Choosing the
newly exposed bit as small as possible therefore cannot increase the sum.
At a minimum the inequalities must be equalities. In either case a legal
step rotates the window without losing minimality.

A second choice at a leading 01 permits an exchange to 10, up to rotation.
At even width that detour can use two pairs. The first pair may cost one
extra 1 in the window and frees the next entrance to recover it. Rotations
let us apply this exchange at any position. Minimizing the sum of the
positions of all ones now puts every one at the front.

Why can there be at most two? Three consecutive ones would force three
consecutive entrances on the rotating path. For consecutive forced
entrances $y,z$ the equation is $4z+3Q=9y+5$. Using it twice gives
$4y<3Q$ at the first of three. The preceding entrance must be free.
Changing its control gives the other successor $y'=y-Q/4$. The exchange
argument still demands two consecutive forced entrances after $y'$.
Neither possible control there satisfies the required bounds. See
[the common calculation and odd case](../lean/SmallMachineMinimize.lean) and
[the even case](../lean/SmallMachineMinimizeEven.lean). Width six is checked
directly in at most two pairs.

At odd width a packed window with two ones begins with a forced flag,
so the actual first input is odd too. This gives exactly the restriction
in the table. There are three choices for the first two restricted bits
and $r$ free bits. [Lean proves injectivity](../lean/SmallMachineHome.lean)
using the fact that the first differing binary digit of two integers
also gives their first differing trajectory parity.

## The finite check and its limitation

The [checker](../claude/machines/switch_home.cpp) inverts each permitted
parity word and independently recomputes the word. From each resulting
vertex it chooses the future parity zero whenever free and follows the
resulting deterministic walk until it joins a known path or repeats.
At a cycle it tries the other legal control at each free vertex and then
resumes this policy. If routes to zero remain missing, it searches from
both ends for a connecting path and replays the controls. Failure to find
a path this way would be inconclusive.

At width 47 there are 140,737,488,355,328 possible starts. The theorem
reduces that to 25,165,824 candidates. The calculation visits 52,898,856
distinct vertices while following the policy and its exits. It finds
12 cycles and needs one additional path from 1 to 0. The visit count
excludes the separate search for that connection. Across widths 5 to
47, at most one such extra path was needed per width.

### What happens when the width grows by one?

[SmallMachinePhase.adjacent](../lean/SmallMachinePhase.lean) gives an exact
correspondence for one restricted family of cycles. At modulus $Q$,
suppose all pair starts are even. Record just the middle values. At
modulus $2Q$, suppose all middle values are even. Record just the pair
starts. **Exactly the same periodic lists occur.** In both readings
successive recorded values $m,n$ satisfy

$$0\le m,n<Q,\qquad T(m)\equiv 2n\pmod Q.$$

For the second reading, halving the even middle always puts the next
start below $Q$. On a cycle this bounds every start. Conversely, the
control chooses the correct half of the doubled modulus, and the guard
is free. For the first reading the even entrance can likewise choose
either of its two possible halves.

When $Q=2^{2r}$, we have $Q\equiv1\pmod3$. If $n=0$ then $T(m)$ is
0 or $Q$. The equation $3m+1=2Q$ is impossible modulo three, leaving
only $m=0$. Thus the common relation cannot take a nonzero recorded
value to zero. An argument that keeps these parity positions even
forever cannot by itself explain how to get home. The useful open
question is how to choose the departures from this relation.

## Reproduce

Run from the repository root. The largest hash table in the full check
takes 512 MiB. Omitting the two width arguments gives a shorter run
through 39.

```sh
python3 -B claude/machines/audit_home.py
c++ -O3 -std=c++17 claude/machines/switch_home.cpp -o /tmp/switch-home
/tmp/switch-home 5 47 > /tmp/switch-home.log
python3 -B claude/machines/audit_home.py --replay --bridges /tmp/switch-home.log
```

The C++ check is outside Lean. The first-return certificates do not rely
on this larger calculation. For an individual search, the arguments
after `--path` are width, start and target. For example,
`/tmp/switch-home --path 46 13809328856699 12418013678396` searches
for the first leg of the width-46 return.
