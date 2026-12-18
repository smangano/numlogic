# Positive paths at every carry switch from 5 onward

15 December 2026. Use the [two-tick graph](switch-zero.md) and
[wire convention](switch-movable.md). Weight means odd inputs minus
pairs. An open path has no requirement on its endpoint.

**Theorem (paper proof with a finite Python check).** At every width
$k\ge5$ there is a legal path from zero of strictly positive weight.
For $k\ne6$ it takes at most $k+13-(k\bmod2)$ pairs. At $k=6$ the
first possible length is 35. At each width the same length and parity
word give at least $2^{\lfloor k/8\rfloor}$ distinct endpoints.

The last claim uses the [Lean endpoint theorem](../lean/SmallMachineEndpoints.lean)
for $k\ge6$ and is trivial at 5. A single **return** to zero of positive
weight would have [stronger consequences](switch-zero.md). We have
no general proof that any of these endpoints can return at affordable
cost. The theorem concerns the modified machine's low residues.

## First pay for most of the initial even steps

Write $p=k\bmod2$, $r=\lfloor k/2\rfloor$, $Q=2^k$, $b=5+p$.
For the general construction take $k\ge25$.

Load $r$ controls, all 1 except the second. Each pair reads 00. They
write a base-four number whose digits are all 1 except at place 1,
scaled by $2^p$. The new row $x_0$ therefore satisfies

$$3x_0+13\cdot2^p=Q.$$

Restart the tick count here. Choose any first three controls $a,u,v$.
All three entrances are free. Direct substitution gives

| $p$ | First $b$ parities | $c_b$ such that $x_b+1=c_b2^{k-b}$ |
|---:|:---:|:---|
| 0 | 10100 | $3+3a+4u+16v-8au$ |
| 1 | 010100 | $3+9a+12u+16v-16au$ |

[Lean checks both rows with all guards](../lean/SmallMachinePrelude.lean).
At an odd tick the ordinary step multiplies $x+1$ by $3/2$.
The wire and reduction change that result by multiples of $Q/2$.
It follows that every tick from $b$ to $k-1$ is odd, under any
continuation. Thus the first $k$ read ticks have $k-3-p$ odd inputs.
Counting the initial loading phase, the path still needs a few more
odd inputs to get ahead.

At odd widths $k\ge7$, $a=u=v=0$ gives exactly $k-6$ consecutive odd
inputs then an even input. [Lean also checks](../lean/SmallMachineLongOdd.lean)
that, over all possible loading digits, at most three of the first
seven read inputs are odd and ticks 5 and 6 cannot both be odd.
Thus $k-4$ is the maximum number of odd inputs among the first $k$
read ticks at those widths, and an all-odd suffix cannot start earlier
than tick 6. This optimality concerns the initial window only.

## A width-independent calculation of the next few parities

For $b\le t<k$ define $H=2^t$. If $x_t+1=c_t2^{k-t}$ then the next
coefficient is

$$c_{t+1}=1+((3c_t+a_tH-1)\bmod 2H).$$

At an odd index $t$ the wire $a_t$ is zero. At an even index it must be
1 if $3c_t>2H$ and is otherwise free. Indeed
$3x_t+1=3c_t2^{k-t}-2$ and $2^{k-t}\ge2$. The representative from
1 through $2H$ handles a wrap at the boundary exactly.
[Lean checks the guard and recurrence](../lean/SmallMachineSurplus.lean).

Choose $5\le j\le13$ and put $m=2j-p$. We have $b\le m\le k$.
After choosing the wires through read tick $m-1$, the next $k-m$
odd steps imply

$$x_k+1\equiv c_m3^{k-m}\equiv c_m3^{b-m}d\pmod{2^m},
\qquad d=3^{k-b}.$$

[Lean checks this loss of precision](../lean/SmallMachineAfter.lean).
Use the inverse of 3 modulo $2^m$ for negative powers. The next $m$
parities starting at $x_k$ now follow ordinary shortcut Collatz on
$z=(c_m3^{b-m}d-1)\bmod 2^m$. They are independent of all later
controls. At odd widths $x_k$ is the intermediate row of a pair,
so tick $k$ itself has no adjustable wire. We may set all remaining
pair controls to 1.

If these $m$ ticks contain $s$ odd inputs, the whole walk has

$$\text{pairs}=r+(k+m)/2=k+j-p,\qquad
\text{weight}=(k-3-p)+s-(k+j-p)=s-j-3.$$

Thus $s\ge j+4$ suffices. The Lean theorem
[`SmallMachineSurplus.positive`](../lean/SmallMachineSurplus.lean)
checks the implication from the two coefficient rows, legality, and
this finite score test to a positive path.

## Why a finite test covers infinitely many widths

The only remaining width parameter is $d$ modulo $2^m$. The exponent
$k-b$ is odd, so $d\equiv3\pmod8$. Test **every** such residue at
$j=5$. For each residue enumerate legal coefficients until some word
earns the needed score. Its witness still works for all larger
precisions because the test only uses these low bits. When increasing
$j$ by 1, lift each failure to its four possible extensions by two
more bits. The table gives the number of failures after each round.

| $j$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Even width | 128 | 479 | 1,528 | 3,572 | 4,949 | 2,922 | 457 | 9 | 0 |
| Odd width | 64 | 256 | 886 | 2,252 | 3,417 | 2,010 | 453 | 95 | 0 |

[The exact check](../claude/machines/switch_credit.py) scores candidates
by splitting the $m$ steps into two short tables. For the first $n$
steps, adding $2^n h$ to the input adds $3^s h$ to the exit if $s$
inputs were odd. Each successful witness is separately checked by
ordinary iteration. The covered sizes at final precision add up to
$2^{23}$ classes for even widths and $2^{22}$ for odd widths. The
recurrence and residue calculation are independent of the size of $k$.

The script replays explicit small witnesses at $5\le k\le24$.
At width 6 it also retains the maximum weight per endpoint at each
length. Keeping only a maximum is exact because continuations from the
same endpoint have the same choices and add the same weights. The
first positive maximum is at 35 pairs.

This is a computer-assisted proof. The finite cover and the assembly
of its witnesses are external to Lean. The direct replays up to 256
and at selected larger widths check the implementation independently
of the reduction.

## Arbitrarily large surplus if the width may vary

Here is a separate paper argument which needs no enumeration of the
cover. Take $j\ge8$, $m=2j-1$, $k=5+10s\ge m$. Use three zero
controls after loading and then all ones. Now $c_6=3$ and the
recurrence gives $c_m\equiv3^{m-5}\pmod8$, independent of $s$.
We can choose $s$ so that

$$c_m3^{5-m}(3^{10})^s\equiv-7\pmod{2^m}.$$

The congruence holds modulo 8 for every $s$. To extend a solution
modulo $2^i$ by one bit, either keep $s$ or add $2^{i-3}$. Exactly
one works because $v_2(59049^{2^{i-3}}-1)=i$ by
[repeated squaring](../lean/SmallMachineRecursive.lean). Adding any
multiple of $2^{m-3}$ then preserves the result, giving arbitrarily
large widths.

Now $x_k\equiv-8\pmod{2^m}$. Its next $m$ parities are 000 followed
by $m-3$ ones. Indeed three halvings give $-1$ modulo $2^{m-3}$,
which stays $-1$ while losing one bit per odd step. The total weight
is $m-3-j-3=j-7$. This is unbounded **across widths**. For instance
at $k=34595$, $j=9$ gives weight $+2$. Larger examples can be
checked with modular powering alone. This proof gives no unbounded
growth at a single width.

## Next question

Let $Y$ be the set of endpoints obtained by freely replacing the last
$\lfloor k/2\rfloor$ controls of a positive witness, keeping them
legal. Let $B$ be the set of residues with a path to zero of
nonnegative weight. Showing $Y\cap B\ne\varnothing$ at unbounded
widths would suffice. Even for the tuned construction the count of
endpoints alone gives no such intersection. A negative-weight path
back could also work if its loss is strictly less than the surplus.

Run `python3 -B claude/machines/switch_credit.py` for the finite test
or `python3 -B claude/machines/audit_movable.py` for the full audit.
