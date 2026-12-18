# Why the local matching test can miss a single one

Use even width $k=2r$, $Q=4^r$, and the notation of
[the reduction to one odd input](switch-one.md). The window count $F$
is the number of ones among the first inputs of the next $r$ pairs.
Each pair has actual input parities $p,q$ and delayed parities $b,u$
exactly $k$ ticks later. A delayed one $b$ is matched when its
preceding middle parity is one. At the beginning of a block this
preceding parity is already fixed by the starting residue.

**Theorem.** Fix any number $d\ge1$ of pairs before a designated pair
and $e\ge0$ pairs after it. There are infinitely many widths with a
start of count one satisfying all of the following.

* The actual and delayed parity blocks along the policy choosing
  delayed zero whenever free are identical. Both read
  $(01)^d\,11\,(01)^e$. The designated entrance is forced.
* Every legal branch through this block has at least one matched
  delayed one. This includes every branch staying within $F\le2$.
* No choice of controls can attain $F=0$ in the first $r$ pairs,
  even without a cap.

Thus a fixed local test that checks only for a surviving match on each
branch, together with equality of the recorded actual and delayed middle
strings along the rotating path, can pass at arbitrary depths. The
examples do not supply periodic orbits of the rotating policy. See
[the two return maps](switch-encounters.md) for a test that uses the
full encounter residues. These examples leave open whether a later encounter, or consistency involving more
information about the next residue, forces an escape.

## Construction

Write $D=d+1$. For $J\ge\max(1,e)$ choose the smallest positive
multiple $s$ of three satisfying

$$
 s+5\cdot3^{J+1}\equiv -20\cdot3^{-D-1}\pmod{4^{e+2}}.
$$

The right side minus $5\cdot3^{J+1}$ is odd and three is invertible modulo $4^{e+2}$. Hence $s$ exists and is at most $3\cdot4^{e+2}$. Set
$H=2+4^{D-1}s$. Take $J$ large enough that $4H<3^{D+J}$,
which is possible by the uniform bound on $s$.

There are arbitrarily large $B\ge3$ such that

$$
 4^{J+1}(4^B H-2)\equiv15\cdot3^J\pmod{3^{D+J+2}}.
$$

Indeed $H\equiv2\pmod3$, so the required residue of $4^B$ is
1 modulo three. The powers of four run through all such residues
modulo $3^n$. This follows by induction from the binomial expansion
of a cube, which gives $v_3(4^{3^i}-1)=i+1$.

Define
$$
\begin{aligned}
 r&=D+1+J+B,\qquad Q=4^r,\\
 N&=2+4^J(4^B H-2)/3^J,\\
 Y_0&=(4N-5)/9,\qquad t=(Y_0-2)/3^D,\\
 x&=2+4^D t.
\end{aligned}
$$

The congruence for $B$ gives $4N-5\equiv18\pmod{3^{D+2}}$.
Thus $Y_0,t$ are positive integers. The bounds

$$
 \frac{Y_0}{Q}<\frac1{3Q}+\frac{H}{9\cdot3^J4^D}
 <\frac1{3Q}+\frac{(3/4)^D}{36},
 \qquad \frac{x}{Q}<\frac{2}{Q}+\frac1{36}
$$

give $x<Q$ and $9Y_0+5<Q/4$. The latter inequality uses $Q\ge4^7$
and $D\ge2$.

## The ordinary orbit and the switched orbit

The first $k$ ordinary parities of $x$ are

$$
 (01)^D\,11\,(01)^J\,(00)^B,
$$

with exit $T^k(x)=H$. Indeed a pair starting at $2+4v$ reads
01 and ends at $2+3v$. The first $D$ such pairs take $x$ to $Y_0$.
Since $4N=9Y_0+5$, this odd input reads 11 and ends at $N$.
The next $J$ pairs take $N$ to $4^B H$ and the remaining $B$ pairs
halve twice each.

In the low graph, use controls $0^{D-1}11\,0^e$ from $x$. The first
$D-1$ pairs stay below $Q$. Write $X$ for the next input. The ordinary
pair there would end at $Y_0=(3X+2)/4$. Control 1 gives instead
$Y=Y_0+3Q/4<Q$. Its middle is odd because $Q/2$ is even. The start
$Y$ is forced. With control 1 its middle is $(3Y+1-Q)/2$ and the
next start is

$$
 Z=(9Y+5-3Q)/4=N+15Q/16<Q.
$$

The bound on $9Y_0+5$ justifies this last absence of a wrap.
The next $e$ pairs have even first inputs and control zero.
Their parities are fixed by the original first $k$ ticks.

## Why the delayed parities agree

Use the [delayed update](../lean/SmallMachineDelayed.lean) with ordinary
exit $h$ and ordinary odd count $S$ over $k$ ticks. The initial value
of $S$ is $D+2+J$. During the first $D-1$ pairs the ordinary exit
$H=2+4^{D-1}s$ produces exactly $D-1$ pairs 01. Thus $S$ is unchanged
and $h_X=2+3^{D-1}s$.

At $X$ the corrected exit is $h_X+3^S$. This is 2 modulo 4 by the
choice of $s$, so the delayed pair is 01. The odd count remains $S$
and $h_Y=(3(h_X+3^S)+2)/4$. At $Y$ the forced control wraps once,
giving corrected exit

$$
 v=h_Y-3^{S-1}=2+3^D(s+5\cdot3^{J+1})/4.
$$

The congruence for $s$ gives $3v\equiv1\pmod{4^{e+1}}$.
Hence $v$ reads 11, with $(9v+5)/4\equiv2\pmod{4^e}$.
There is no second wrap. All following $e$ delayed pairs therefore
read 01. In particular this whole path chooses delayed zero whenever
free.

## The local obstruction

Begin the test one ordinary pair into the construction, at $T^2(x)$.
The omitted pair had delayed middle one, so the feeder for the first
possible delayed one is fixed to one. The new start has $F=1$ and
its actual block is $(01)^d\,11\,(01)^e$. The first $r$ first-tick
parities include just the designated one, since the additional pair
entering the window from the omitted pair has delayed first bit zero.

Until the designated pair, the distinguished path is the unique choice
that keeps appending zeros. The other control flips the newly exposed
bit. Hence every branch has a first delayed one no later than the
designated forced choice, and it shares the preceding odd middle with
the distinguished path. This proves the matching claim. The original
one stays in the window until the designated pair is consumed. By then
a new one has entered and the earliest possible removal of this new
one is at step $r+1$. This proves the time bound.

## Reproduce

Run `python3 -B claude/machines/switch_single.py` for direct integer
replay at widths 4096, 8206 and 12176, including all legal branches
through the indicated blocks. With two arguments $d,e$ it computes
parameters using only modular arithmetic. For instance,
`python3 -B claude/machines/switch_single.py 8 8` gives
$k=10{,}723{,}115{,}196$ without constructing $2^k$.
