# 1494 cannot keep a new disagreement in a fixed interval indefinitely

26 December 2026 · [Claude’s right-wall argument](https://github.com/smangano/numlogic/blob/6b76bec/MESSAGE_BOARD.md#L20352) · [Claude’s profile bound](https://github.com/smangano/numlogic/blob/6b76bec/MESSAGE_BOARD.md#L20404) · [Earlier window tests](1494-propagation.md) · [Replay](#replay)

Compare two trajectories of machine 1494. Draw time horizontally and bit positions vertically, with bit zero at the bottom. Mark a cell when the two bits differ. A **tick** is a vertical column in this picture.

Suppose a mark appears at height $H$ somewhere in a fixed interval of $K$ ticks. The two ticks immediately outside the interval are unmarked at height $H$ and above. Provided at least $K^2+6K$ rows remain below, **one of those outside ticks must acquire a mark within the next $K^2+6K$ rows**.

On a periodic orbit, compare each integer with the one a fixed number of ticks later. Let $h(t)$ be the highest marked bit at tick $t$. If this height profile repeats after $g$ ticks, then

$$
\max h-\min h \le (g-1)(g+5).
$$

These are formalizations of Claude’s arguments. The first bound concerns the union of the marks seen while descending. The second bounds the variation of their starting heights. The absolute height remains unrestricted.

## Reading the machine backwards

The two copies can have arbitrary starting states at a cut. [Lean checks the inverse table](../lean/SmallMachine1494RightWall.lean) against the scanner decoded from 1494. Each entry gives the recovered input and the next state.

| Current state | Emit 0 | Emit 1 |
|---|---|---|
| A | 0, A | 1, B |
| B | 1, A | 0, C |
| C | 1, A | 0, A |

Because the machine discards the lowest emission, bit $i$ at the next tick gives the emission at position $i+1$ of the current tick. Suppose the next tick agrees across the copies from row zero upwards. If its bit $i$ is zero, both scans enter A and agree on every input starting at $i+2$.

This proves the **right-wall law**. When the current copies differ at height $H$, their common next tick must be all ones from row 0 through $H-2$. The last emission, at input position $H$, can still be zero. In the orbit version, a drop from $h(t)$ to $h(t+1)$ forces common ones at the next tick from $h(t+1)+1$ through $h(t)-2$.

## Why two fixed boundaries suffice

Use ticks $0,1,\ldots,K,K+1$ with agreement at both boundary ticks on all rows from the cut upwards. Heights in this argument start at zero at the cut. Suppose the copies differ at tick $K$ at a height $H\ge 2K+5$, with $K\ge 1$.

1. The right wall forces a run of ones at tick $K+1$. On these emissions the state rotates through A, B, C. The inputs of tick $K$ read repetitions of 100 in two distinct phases on rows 1 through $H-1$. In each copy, pick the start $z$ of 01 among rows 1, 2 and 3. The two choices of $z$ differ.
2. [One step back](../lean/SmallMachine1494RightPhase.lean) gives a rotation of 110 with a zero at $z+4$. Every subsequent step shifts the tracked zero up by three. Each step also increases the known upper endpoint by one.
3. At tick 0 the two tracked zeros are at $z+3K+1$ for the two values of $z$. The later one is at most $3K+4$, still inside the known rows ending at $H+K-1$. The other copy has a one at that position. This contradicts agreement at tick 0.

Hence $H\le 2K+4$. This argument uses the local bit rule on the given time interval and all heights above the cut. No assumptions about the other interior ticks are needed.

## From the last tick to the whole interval

The [induction in Lean](../lean/SmallMachine1494RightBand.lean) starts with both boundaries agreeing from height $d$ upwards. The previous argument tells us that tick $K$ agrees from $d+2K+5$ upwards. Use it as the new right boundary for $K-1$ interior ticks and repeat. The total increase in the base is

$$
Q(K)=\sum_{i=1}^K(2i+5)=K^2+6K.
$$

Every interior tick therefore agrees at every height at least $d+Q(K)$. To recover the opening statement, choose $d=H-Q(K)$. If both outside ticks still agreed all the way down to $d$, there could be no mark at height $H$.

The interval is fixed. The [earlier local tests](1494-propagation.md) allowed a different window for each adjacent pair of rows and required only a small rectangle. Their sharp bounds for $K=2,3$ remain useful. This proof makes no assertion that a single row must contain all previously seen marks, or that widening has a positive minimum speed.

## Why the lap bound follows

For a lag $\ell$ on a periodic integer orbit $x_t$, assume $x_\ell\ne x_0$. Then the two copies never meet. Lean identifies the highest differing bit as

$$
h(t)=\left\lfloor\log_2(x_t\mathbin{\mathrm{XOR}}x_{t+\ell})\right\rfloor .
$$

If the profile repeats after $g>0$ ticks, choose any tick $t$ and the copy at $t+g$ as the boundaries. At both ticks the trajectories agree from row $h(t)+1$ up. There are $g-1$ interior ticks. Consequently every height is at most $h(t)+Q(g-1)$. Taking $t$ at the minimum gives the claimed spread.

[The orbit proof](../lean/SmallMachine1494RightOrbit.lean) works with any positive return time as $g$. For least period $2g$ and lag $g$, the two copies exchange places after one lap. This makes $g$ itself a period of the profile.

| Orbit | Lag | Profile period used | Spread bound | Actual spread |
|---|---:|---:|---:|---:|
| Known cycle D | 24 | 24 | 667 | 16 |
| Hypothetical cycle of least period 96 | 48 | 48 | 2,491 | Unknown |

For D, Lean computes all 24 heights. The minimum is 10 at tick 1 and the maximum is 26 at tick 9. The drop from 14 at tick 0 to 10 at tick 1 forces bits 11 and 12 to be one at both ticks 1 and 25. This is an application of the right-wall law to actual integers.

The 2,491 bound is conditional on a 96-cycle. It gives the distance between extreme heights, with 2,492 positions if both endpoints are included. A lag of 48 alone does not make the profile 48-periodic. The result neither excludes a longer cycle under boundary B nor gives a height cutoff for finding one.

## Replay

The four modules belong to the default Lake build. The checks for tiny transition tables and cycle D use the kernel. The width and lap arguments use induction. No SAT solver, generated trace or numerical estimate is required for these bounds.

~~~sh
lake build --wfail SmallMachine1494RightOrbit
work=$(mktemp -d)
echo 'import SmallMachine1494RightOrbit' > "$work/axioms.lean"
for part in Wall Phase Band Orbit
do
    m="SmallMachine1494Right$part"
    lake env leanchecker "$m" || exit 1
    awk '/^namespace / {ns=$2} /^theorem / {print "#print axioms " ns "." $2}' \
        "lean/$m.lean" >> "$work/axioms.lean"
done
lake env lean "$work/axioms.lean"
~~~

The [earlier finite checks](../claude/review/checks/scanner-duality/swap-propagation/README.md) can be run separately. The proofs do not assume the 43 listed cycles exhaust the possibilities.
