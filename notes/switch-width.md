# How far above the switch can a cycle go?

**Paper proof.** The bound below is independent of the switch position.
It controls the part of a periodic orbit that cannot be read off from the
low bits of its rational Collatz counterpart.

## The rule and the bound

Fix $k\ge1$ and $Q=2^k$. The [switched rule](five-state-switch.md)
$H_k$ halves even inputs. For an odd input, drop bit 0 and process the
remaining bits from low to high with initial carry 2. A bit $b$ in
carry $c$ emits $(b+c)\bmod 2$. A zero reduces the carry by one,
stopping at zero. A one sets it to 2, except that a one read in carry
zero **below** bit $k$ sets it to 1. Finish on the infinite zero tail.

Take a positive cycle of $p$ ticks with $s$ odd inputs. Write
$x_i=Qh_i+r_i$, $0\le r_i<Q$. Let $w_i$ be the binary length of $h_i$,
with length zero for $h_i=0$. Put $m=\min_i w_i$ and $W=\max_i w_i$.
Define $L=\mathrm{lowbit}(s)$ to be the largest power of two dividing
$s$. For example $\mathrm{lowbit}(24)=8$. Necessarily $s>0$ and

$$
\frac12\le\frac{s}{p}<\log_3 2.
$$

The high widths satisfy

| Case | Minimum $m$ | Maximum $W$ |
|---|---:|---:|
| $p<2s$ | $0$ | at most $s$ |
| $p=2s$ | at most $2L$ | at most $s+2L$ |

Both bounds in the balanced row are attained simultaneously for
$s=4$ at infinitely many switch positions. At odd $s$ the minimum
can be at most two bits, regardless of the length of the cycle.

### Two elementary restrictions

The ordinary shortcut step on odd $x$ gives $(3x+1)/2$. Each switch
from carry 0 to 2 instead of 1 adds a nonnegative power of two to
that result. Indeed, the emitted bit is unchanged, and each extra
unit of carry has the weight of the next output bit. Thus multiplication
of the step ratios gives $1>3^s/2^p$. There must be an odd tick because
repeated halving cannot cycle on positive integers.

For an odd $x<Q$ the rule is ordinary shortcut Collatz and gains at most
one bit. For an odd $x\ge Q$ the top one sets the carry to 2. The next
two zeros emit 0 then 1, so taking the dropped low bit into account,
the length increases by exactly one. Even ticks lose one bit. Summing
length changes gives $p-s\le s$, with equality whenever the cycle
stays at or above $Q$. Also $W\le m+s$, by following a minimum to a
maximum. This proves the first row and settles the second if $m=0$.

## A periodic orbit viewed from the top

Suppose $m>0$. Align the words at their highest one. Let $b_j$ denote
the bit at distance $j$ down from that one for $0\le j<m$. In particular
$b_0=1$. Even steps preserve every one of these columns.

An odd step sets $b'_1=0$ if that column exists. For $2\le j<m$,

$$
b'_j=b_{j-2}\ \mathrm{XOR}\ (b_j\ \mathrm{AND}\ \neg b_{j-1}).
$$

Indeed the output top moves up one place, and the input bit read for
column $j$ is the old column $j-2$. Its incoming carry is odd exactly
when the previous two bits in reading order were 1 then 0. Both of
these lie at or above the switch since $j<m$. No assumption on the
carry entering the high part is needed.

Now sample the columns just before each odd step. There are $s$ samples
per circuit, and the formula above advances by one sample. Every
odd-indexed column vanishes throughout, while each even-indexed one
is lit at some sample. To prove this, start from $b_0=1$ and $b'_1=0$.
If $b_{2r-1}$ vanishes, then $b_{2r}$ toggles whenever $b_{2r-2}=1$,
so it is lit somewhere. The next column, if present, evolves by
$b'_{2r+1}=b_{2r+1}\ \mathrm{AND}\ \neg b_{2r}$. It must go dark
and stay dark. Periodicity makes it zero everywhere.

Put $d=\lceil m/2\rceil$ and pack the remaining columns into
$B(z)=\sum_{j=0}^{d-1} b_{2j}z^j$ over $\mathbb F_2$. At each sample
$B$ is multiplied by $1+z$ modulo $z^d$. A circuit therefore gives
$(1+z)^s B=B\bmod z^d$. Since $B(0)=1$ we can cancel $B$. Writing
$s=L u$ with $u$ odd, repeated squaring gives

$$
(1+z)^s=(1+z^L)^u=1+z^L+\text{terms of higher degree}.
$$

Consequently $d\le L$, giving $m\le2L$ and $W\le s+2L$.

## Examples and checks

For every positive multiple $k$ of 12 the word $11110000$ occurs from

$$x_0=\frac{13+5692Q}{35}.$$

The high parts in order are $162,277,672,1041,2602,1301,650,325$.
Their widths go from 8 to 12 and back. Here $s=L=4$. The correction
masks on the four odd steps are $34,256,32,1040$. At $k=12$ the
starting value is $666127$.

For an example with odd $s$, take $k=3099+4732j$, $j\ge0$. The word
$10111111000000$ starts at $(3389+28564Q)/14197$ with high parts
$2,5,2,5,8,20,35,85,128,64,32,16,8,4$. The minimum width 2
attains the bound for $s=7$. A third example, starting at $8388737$ for $k=8$,
has period 48 and $s=24$. It attains $m=16$ and repeats in the
sense below for $k=8+1078560j$.

**Why the examples recur.** The following finite certificate suffices.
Start with the rational shortcut cycle $A_i/D$ of the given parity
word, $D$ positive odd. At the observed cutoff $Q_0$ compute
$Z_i=(Dx_i-A_i)/Q_0$. Check these are nonnegative integers. Write
$Z_i=Dh_i+u_i$ with $0\le u_i<D$, checking the quotient is really
the observed high part. For odd steps check that the carry entering
the high part equals $\lfloor3u_i/D\rfloor$.

Then $x_i(Q)=(A_i+QZ_i)/D$ is integral for powers of two $Q\ge Q_0$ with
$Q\equiv Q_0\bmod D$, and the parity stays fixed. The quotient and
carry stay fixed too. The expressions whose floors are taken,
$Z_i/D+A_i/(QD)$ and $3u_i/D+(3A_i+D)/(QD)$, decrease to limits
with the same floors as at $Q_0$. Hence the same masks apply. The
cycle equations hold for all such $Q$ because they are affine in $Q$
and hold both at $Q_0$ and formally at $Q=0$ by the rational cycle.
The starting congruence recurs whenever the exponent increases by a
multiple of the order of 2 modulo $D$.

**Caution at small cutoffs.** At $k=5$ the cycle
$2091,5185,8866,4433,10810,5405,8364,4182$ stays above the switch.
Extending that particular affine formula fails. At its first input
$A_0=101$, $D=175$, $Z_0=11432$, $h_0=65$, $u_0=57$. The observed
carry is 1 while its limiting value is 0, so the lowest high one
would trigger an extra correction. The same parity word $11010100$
does recur with a **different** formula $(101+11936Q)/175$ at
$k=14+60j$.

The following Python 3 check performs the scan directly. It starts with
$D=2^p-3^s$. In the first example it cancels a common factor of 5
to permit the shorter stride 12.

~~~python
def tick(x, k):
    if x % 2 == 0:
        return x // 2
    y, c = 0, 2
    for j in range(1, x.bit_length() + 2):
        bit = (x >> j) & 1
        y |= ((bit + c) & 1) << (j - 1)
        if bit:
            c = 1 if j < k and c == 0 else 2
        else:
            c = max(c - 1, 0)
    return y

def check(k, x, p, stride, divisor=1):
    Q, xs, a = 1 << k, [], 0
    for i in range(p):
        xs.append(x)
        if x & 1:
            a = 3*a + (1 << i)
        x = tick(x, k)
    assert x == xs[0] and len(set(xs)) == p
    s = sum(x & 1 for x in xs)
    D = (1 << p) - 3**s
    assert D > 0 and D % divisor == a % divisor == 0
    D, a = D // divisor, a // divisor
    assert pow(2, stride, D) == 1
    stable = True
    for x in xs:
        z, rem = divmod(D*x - a, Q)
        assert rem == 0 and z >= 0 and (x-a) % 2 == 0
        h, u = divmod(z, D)
        stable &= h == x // Q
        if x & 1:
            stable &= (3*(x % Q)+1) // Q == 3*u // D
            a = (3*a + D) // 2
        else:
            a //= 2
    widths = [(x >> k).bit_length() for x in xs]
    assert max(widths) <= s + 2*(s & -s)
    return s, min(widths), max(widths), stable

assert check(12, 666127, 8, 12, 5) == (4, 8, 12, True)
assert check(3099, (3389 + (28564 << 3099)) // 14197, 14, 4732) == (7, 2, 8, True)
assert check(8, 8388737, 48, 1078560) == (24, 16, 23, True)
assert check(5, 2091, 8, 60) == (4, 7, 9, False)
assert check(14, 1117483, 8, 60) == (4, 7, 9, True)
~~~
