# When can a positive endpoint get back to zero?

15 December 2026. This follows [the positive open paths](switch-credit.md)
and Claude's reverse search reported on the [message board](../MESSAGE_BOARD.md).
It concerns the low graph of the carry-switch machine.

## Which question are we answering?

Fix $k$, set $Q=2^k$ and $r=\lfloor k/2\rfloor$. Run
[`program(k)`](../claude/machines/switch_credit.py) from residue zero.
Keep all but its last $r$ pair controls. The set $E_k$ consists of the
endpoints of **all** legal choices for those last $r$ controls. All
have the same initial credit $W>0$, by [the delay theorem](switch-movable.md).
A pair earns its number of odd inputs minus one. During the return
we measure the running balance at pair boundaries, starting at $W$.
We allow a walk to end immediately if it is already at zero.

| Requirement at some endpoint in $E_k$ | Result |
|---|---|
| Finish at zero with strictly positive total weight | Verified at every width 5 through 45. Open in general. |
| Also keep the balance nonnegative along the return | Verified through 45. Impossible for the present prefix at every $k=133+2^{22}n$. |
| Keep the balance strictly positive throughout | Already impossible for the present prefix at width 6. |

Only the first requirement is needed for the [balanced-block theorem](switch-zero.md).
It allows temporary losses and intermediate visits to zero. The new
infinite family of counterexamples concerns an additional restriction.

## Explicit returns

[Lean certificates](../lean/SmallMachineClosed.lean) supply both open walks and
the return at each width. Each pair is checked against the original
transition and guard, with the same credit on both open walks. The
closing word has nonnegative weight and stays at or above zero credit.
[The audit](../claude/machines/audit_close.py) separately checks that
the original controls really are the output of the Python program and
replays the parity words. In every row $W=1$.

| Width | Open pairs | Chosen endpoint | Further pairs | Minimum balance | Final balance |
|---:|---:|---:|---:|---:|---:|
| 5 | 16 | 0 | 0 | 1 | 1 |
| 6 | 35 | 17 | 11 | 0 | 1 |
| 23 | 29 | 8,151,359 | 11 | 1 | 7 |
| 31 | 39 | 840,658,476 | 22 | 0 | 2 |
| 36 | 44 | 32,748,122,588 | 25 | 0 | 4 |
| 43 | 49 | 1,421,694,552,026 | 31 | 0 | 4 |
| 45 | 53 | 17,468,718,217,112 | 21 | 0 | 2 |

These are witnesses. The [search](../claude/machines/switch_close.py)
optimizes the extra length for the final-score question. At eight widths
we used alternative witnesses to keep the running balance nonnegative.
For example, at width 31 the shortest return in the search uses 21 more
pairs and the displayed certificate uses 22. At width 36 the shortest
extra length found by exhaustive search is 25, greater than $0.6k$.
Minimality is computational and outside the Lean checks.

The search grows a forward set from the fixed stem and works backwards
from zero. For a target $y$, an intermediate $M$ satisfies $T(M)=y$ or
$y+Q$, where $T$ is the ordinary shortcut step. For each $M$ there is
at most one predecessor per input parity, given by $2M$ or
$(2M-1)/3$ modulo $Q$. The original wire and its legality are then
determined. This avoids a full array of $2^k$ entries. The search
still has exponential worst-case cost.

## Two obstructions to a running balance rule

**Width 6.** The fixed stem ends at 62 with weight $-1$. Its three
remaining controls earn 2 and give exactly the endpoints
$1,5,17,22,53$. Consider the set

$$S=\{1,4,5,6,8,10,13,17,20,22,24,26,29,53,56\}.$$

Every legal edge from $S$ either loses one unit or has weight zero
and ends in $S$. Starting with credit one, any path that stays strictly
positive must stay in $S$. Zero is outside $S$.
[Lean checks the invariant and every three-control choice](../lean/SmallMachineSix.lean).
The certificate from 17 uses controls 00011111111. Its balances are
$1,1,1,1,0,0,0,1,2,2,1,1$. This illustrates why a temporary zero
can matter.

**An infinite family.** Take $k=133+2^{22}n$. After loading the first
$r$ pairs, the selection rule in the Python program uses the ten
controls 0011011110. This is a finite check of the deterministic
selection order. At width 133 there is no candidate at $j=5,\ldots,9$,
and the selected word is first at $j=10$. These tests use only
$3^{k-6}$ modulo powers of two up to $2^{19}$. The value is unchanged
along the progression because $3^{2^{22}}\equiv1\pmod{2^{24}}$.
The [audit](../claude/machines/audit_close.py) checks this link to
the program. The Lean proof takes the explicit ten controls as its
hypothesis and also proves the launch is legal.

Write $x_t$ for the row at tick $t$ after loading. The recurrence in
[the positive-path proof](switch-credit.md) gives
$x_t+1=c_t2^{k-t}$ in the odd run. At ticks 20, 22 and 24 the
coefficients are 729531, 3420051 and 1420331. At both 20 and 22,
$3c_t>2^{t+1}$, so the first two nominally replaceable controls
are forced to be 1. [Lean checks these rows](../lean/SmallMachineLaunch133.lean).
Consequently every legal continuation satisfies

$$x_k+1\equiv 1420331\cdot 3^{k-24}\equiv5397489\pmod{2^{24}}.$$

This fixes the next 24 parities. The first 19 include 14 odd inputs,
so the balance at the endpoint $x_{k+19}$ is $14-10-3=1$.
The five parities starting there are **00001**. The first two
return pairs therefore lose one unit each. The final 1 excludes
zero both at the endpoint and one pair later, since from zero the
next $k$ parities are all zero. The balance must pass through
$1,0,-1$ before a return can finish.
[Lean checks the period, signature and impossibility of a nonnegative return](../lean/SmallMachineOverdraft.lean).

The chosen stem is essential. At width 133, using 1111011010 for
the ten controls instead, followed by 10 and then 64 ones, gives
the same credit at the same time. The next two pairs read 01 and 11.
This example avoids the immediate loss. It gives no guarantee of a
subsequent return.

## A way to account for the cost of steering

Let $P_i(x)$ be the parity at tick $i$ of ordinary shortcut Collatz
from $x$. Put $p=k\bmod2$ and let $G(x)$ be 1 at a forced entrance,
0 otherwise. Define

$$R(x)=\sum_{i=0}^{r-1}P_{2i+p}(x)-(1-p)G(x).$$

It is between zero and $r$, and $R(0)=0$. For an edge $x\to y$
write $a$ for its control, $q$ for the intermediate parity, $w$ for
its weight and $b=P_k(x+aQ)$ for the first parity affected by $a$.
The [exact accounting identity](../lean/SmallMachineReserve.lean) is

$$
w+R(y)-R(x)=
\begin{cases}
q-G(y) & k\text{ even},\\
(x\bmod 2)-G(x) & k\text{ odd}
\end{cases}
\quad {}+ b+G(x)-1.
$$

The first term is nonnegative. A forced entrance is odd and a forced
successor requires an odd intermediate input, since halving an even
intermediate gives a row below $Q/2$. The remaining term can be
negative only if a free control selects $b=0$. Call that a deviation.
Thus a path from $x$ to zero with $D$ deviations earns at least
$R(x)-D$. Finding one with $D<W+R(x)$ suffices to close profitably,
regardless of its length. This sufficient condition can miss good paths.

Choosing $b=1$ whenever free keeps the adjusted gain nonnegative.
Every cycle of this policy has nonnegative weight. Strict positivity
does not follow. At even widths the policy can stay at 1, and at odd
widths it can stay at 2, both with weight zero. Nor does the policy
guarantee a return to zero.

## What remains

[Lean proves an exact split](../lean/SmallMachineRepay.lean) for a positive
walk already reaching $y$. A return with positive final total exists
if and only if both of the following hold.

1. There is a path of any weight from $y$ to zero.
2. Some positive cycle is reachable from zero and has a route back.

For sufficiency, go home first. Then travel to the cycle, repeat it
enough times to cover all losses, and return. For necessity the
profitable closed walk itself supplies the cycle in the sense of a
closed walk. If desired, decomposing a positive closed walk gives
a positive simple cycle in the same component.

The [return-length argument](switch-return-length.md) also shows that
for almost all widths even an unscored return from this family needs
more than $(\log_2 k)/12$ extra pairs. A bounded list of short
connectors cannot suffice.

## Reproduce

Run `python3 -B claude/machines/audit_close.py` for the clean build and
axiom checks. Add `--replay` to run the independent Python checks alone.
For a fresh search try `python3 -B claude/machines/switch_close.py 5 25`.
