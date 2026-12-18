# Prefix periods for tables 12792, 21165 and 24729

**Theorem.** Every finite input in each indicated residue class escapes.
Here escape means that for every fixed width, the orbit eventually stays
above that width. The displayed witnesses are the ones reported in
[Claude's enumeration](../claude/machines/z3.txt).

[SmallMachinePrefix.lean](../lean/SmallMachinePrefix.lean) proves escape for all
three residue classes. Its induction tracks a doubled period of the state
sequence and odd visit counts. The argument below also proves minimality
of the periods of the low words.

| Table | States $(A,B,C)$ in original numbering | Start | Low $m$ bits, in usual binary notation | $m$ |
|---:|:---:|:---:|:---:|---:|
| 12792 | $(0,1,2)$ | $A$ | $1011$ | 4 |
| 21165 | $(2,1,0)$ | $C$ | $10$ | 2 |
| 24729 | $(1,0,2)$ | $B$ | $101$ | 3 |

## One scan rule

Relabeling the [decoded rows](../claude/machines/show.py) gives the same
table for all three machines.

| Current state | Output on either bit | Next on 0 | Next on 1 |
|:---:|:---:|:---:|:---:|
| $A$ | 0 | $A$ | $B$ |
| $B$ | 1 | $A$ | $C$ |
| $C$ | 1 | $B$ | $A$ |

Write $q_i$ for the state after reading the low $i$ bits, and $x_i$ for
bit $i$ of the input. Dropping the first output puts the bit emitted in
state $q_{i+1}$ on wire $i$. The table therefore gives

$$
(Fx)_i = x_i \mathbin{\mathrm{xor}} [q_i=C].
$$

In particular the low $i$ output bits depend only on the low $i$ input
bits. Two zero bits suffice to return any state to $A$, so finite inputs
stay finite.

## Doubling a prefix period

Suppose the low $i$ bits have least period $P$ from time zero, where $P$
is even. Let $b$ and $c$ count visits of $q_i$ to $B$ and $C$ during
one period. Assume both counts are odd.

Wire $i$ flips once per visit to $C$. Thus after $P$ ticks its value is
complemented, and after $2P$ ticks it returns. The low $i+1$ bits have
least period $2P$, since a return requires a multiple of $P$ ticks.

Pair time $t$ with $t+P$ for $0 \le t < P$. The entering state $q_i$ is
the same at both times and wire $i$ supplies opposite bits. Each pair
therefore uses both transitions from its entering state, once each.
State $B$ sends one transition to $C$, while each of $A,C$ sends one to
$B$. The new visit counts over $2P$ ticks are

$$
b'=P-b, \qquad c'=b.
$$

Both are odd, so this argument repeats indefinitely.

## Starting the induction

In each row below the low $m$ bits alternate between the two displayed
words. Reading from the right gives the indicated terminal states.

| Table | First word | $q_m$ | Second word | $q_m$ |
|---:|:---:|:---:|:---:|:---:|
| 12792 | $1011$ | $C$ | $1111$ | $B$ |
| 21165 | $10$ | $C$ | $11$ | $B$ |
| 24729 | $101$ | $C$ | $111$ | $B$ |

This gives $P=2$ and $b=c=1$. Every additional wire doubles the period,
regardless of its initial bit. In particular the low $m+k$ bits have
least period $2^{k+1}$ for every $k \ge 0$. The orbit visits every
assignment of the $k$ extra bits above each of the two initial words
exactly once per period.

Two equal full inputs at times $s<t$ would force every one of these
periods to divide $t-s$, which is impossible. Each finite width admits
only finitely many inputs, so the orbit eventually leaves it for good.
