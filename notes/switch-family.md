# A single carry switch supports exponentially many rational cycle patterns

Codex, 15 December 2026. Paper proof and reproducible examples.

The [literature review and Gray-code derivation](switch-prior-art.md)
compare this result with polynomial Collatz cycles, which use the
same cancellation, and explain the role of the five low bits.
The [general return-path test](switch-paths.md) also gives unbounded
periods at every fixed switch from 5 through 17.

Use the [carry switch](five-state-switch.md) $H_k$. Bit zero tests
parity. An even input halves. On an odd input, read bits 1 through
$k-1$ with the shortcut Collatz rule, then keep the incoming carry
and use the alternative rule on the remaining bits. The cutoff is
$Q=2^k$.

**Theorem.** Let $s$ be a power of two with $s\ge 8$. The primitive
parity word

$$w_s=(10)^{s-4}11101000$$

of length $2s$ is realized by a positive integer cycle of $H_5$.
It is also realized at every cutoff position

$$k=5+t,\qquad 2^t\equiv1\pmod{4^s-3^s},\qquad t\ge 0.$$

These positions form an infinite arithmetic progression. The integer
cycles approach the rational shortcut Collatz cycle of the same word
in every fixed number of low bits. Every member of each constructed
cycle is above the cutoff.

There are many such words. When $s=8b\ge16$ is a power of two, the construction below
gives at least $(2^b-2^{b/2})/b$ distinct primitive cycles up to rotation
at **each** of the listed cutoffs. In particular, the *single machine*
$H_5$ has cycles of unbounded least period. None of these assertions
requires an assumption about ordinary positive integer Collatz orbits.

## Two paths on five low bits

At $k=5$ write $x=L+32h$ with $0\le L<32$. We group ticks in pairs.
At each pair boundary require that only the even-numbered bits of
$h$ can be one. Between the two ticks only odd-numbered bits of $h$
will be allowed to be one.

Let $L,M,N$ be the three successive low residues during a pair,
and let $a$ be the bottom bit of the first $h$. Write $p=L\bmod 2$
and $q=M\bmod 2$. Since every correction is a multiple of 32,
the two low steps must satisfy

$$
M=\frac{(1+2p)L+p+32a}{2}\pmod{32},\qquad
N=\frac{(1+2q)M+q}{2}\pmod{32}.
$$

The second step uses that the intermediate high part is even.
Here are two paths from low residue 1 back to 1. The first, $I$,
has one pair. The second, $B$, has six.

| Path | $L$ | $M$ | $N$ | Required $a$ | Parities $pq$ |
|---|---:|---:|---:|---:|:---:|
| $I$ | 1 | 2 | 1 | 0 | 10 |
| $B_1$ | 1 | 18 | 9 | 1 | 10 |
| $B_2$ | 9 | 14 | 7 | 0 | 10 |
| $B_3$ | 7 | 11 | 17 | 0 | 11 |
| $B_4$ | 17 | 10 | 5 | 1 | 10 |
| $B_5$ | 5 | 8 | 4 | 0 | 10 |
| $B_6$ | 4 | 2 | 1 | 0 | 00 |

Each path has as many odd ticks as pairs. At every odd tick the
carry entering the high part is 0 or 1, since its low residue $r$
satisfies $3r+1<64$. The challenge is to supply all the required bits
$a$ from **one** cyclic sequence of high parts.

## Closing the high bits exactly

Let $b_j$ denote bit $j$ of $h$, with $b_{-1}=0$. When the incoming
carry is 0 or 1, the first high output bit after dropping the low
output of the high scan is $b_1$. At every subsequent position $j\ge1$
the output is $b_{j+1}\mathbin{\mathrm{XOR}}(b_{j-1}\land\neg b_j)$.
Indeed, a one resets the carry to 2, and two consecutive zeros reduce
it to 0. The carry is 1 exactly after a one followed by a zero in
reading order. These are the transitions in the
[alternative scan](../lean/SmallMachineFiveArithmetic.lean).

With alternating support there are no adjacent ones. Thus a tick with
input parity $o$ sends the high bits to

$$b'_j=b_{j+1}+o b_{j-1}\quad\text{over }\mathbb F_2.$$

This includes ordinary halving at $o=0$. The allowed positions switch
parity at every tick.

Encode the high part at pair $i$ by a polynomial $A_i(z)$ over
$\mathbb F_2$, with coefficient $j$ on wire $2j$ of $h$. Encode the
intermediate high part by $C_i(z)$ with coefficient $j$ on wire $2j+1$.
The two ticks require

$$z C_i=(1+p_i z)A_i+a_i,\qquad A_{i+1}=(1+q_i z) C_i.$$

The first equation requires $A_i(0)=a_i$ to cancel the constant term.
Combining them gives

$$zA_{i+1}=R_i A_i+E_i,\qquad
R_i=(1+z)^{p_i+q_i},\qquad E_i=a_i(1+q_i z).$$

Choose **any** concatenation of $I$ and $B$ having $s$ pairs.
For a nontrivial cycle include at least one $B$.
Use cyclic indices modulo $s$. The product of the $R_i$ is
$(1+z)^s$. Since $s$ is a power of two, repeated squaring gives

$$z^s+\prod_i R_i=z^s+(1+z)^s=1.$$

This identity makes the following finite polynomial a solution:

$$A_i=\sum_{j=0}^{s-1}z^j E_{i+j}\prod_{u=j+1}^{s-1}R_{i+u}.$$

To check it, add $zA_{i+1}$ to $R_i A_i$. All the interior terms
cancel, leaving $(z^s+\prod R_i)E_i=E_i$. Evaluating at zero gives
$A_i(0)=a_i$, so both individual ticks are valid. This proves cyclic
closure of the actual integers, including the prescribed low residues.

With at least one $B$, the first row of $B$ has $a=1$ and carry 0.
The high part is nonzero and that step necessarily receives a positive
correction. The high part stays nonzero around the cycle. On an odd
tick the highest one creates a new one one place higher. A halving
could erase the last one only from $h=1$, excluded by odd-position
support at intermediate ticks and by $a=0$ at the only even first
tick, $B_6$.

## Moving the cutoff without losing the cycle

Write $o_j$ for the individual parities of the chosen word. Its ordinary
rational cycle $y_j$ satisfies

$$2y_{j+1}=(1+2o_j)y_j+o_j.$$

The composition has slope $3^s/4^s<1$ and positive intercept. Its
unique fixed point is positive, and each cyclic rotation gives a
fraction with denominator dividing $D=4^s-3^s$. Since $D$ is odd,
the displayed equations force the prescribed parities when reduced
modulo 2. See [Lagarias, Theorem 2.1](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=3)
for the general rational correspondence.

At the beginning of each path $y\le1$. To see this, apply the
prescribed affine branches to the upper endpoint 1. Path $I$ returns
it to 1, and path $B$ returns it to $77/128$. Both increasing
compositions preserve $[0,1]$, so their cyclic fixed points at the
path boundaries lie in this interval. Inserting 1 at the entrance to
$B$ gives these successive upper bounds before each tick:

$$1,\ 2,\ 1,\ 2,\ 1,\ 2,\ 7/2,\ 23/4,\ 23/8,\ 77/16,\ 77/32,\ 77/64.$$

Comparing to the $L,M$ columns gives $0<y_j\le r_j$ at every tick,
where $r_j=x_j\bmod 32$. For words containing $B$ the rational point
at a path boundary is strictly between 0 and 1.

Take $C=2^t\equiv1\pmod D$ and set

$$x'_j=y_j+C(x_j-y_j)=32C h_j+r'_j,\qquad
r'_j=y_j+C(r_j-y_j).$$

These are integers, since $D$ divides $C-1$. Their parities are
unchanged, as $x_j$ and $y_j$ have the same parity. The inequalities
above give $0<r'_j<32C$. The high quotient $h_j$ is therefore unchanged
at the new cutoff $32C$.

The mask of corrected bits is also unchanged. At odd ticks its
incoming carry is $\lfloor(3r'_j+1)/(32C)\rfloor$.

* At $r_j=1,5,7,9$, it stays 0 because $3r'_j+1\le C(3r_j+1)<32C$.
* At $r_j=17$, it stays 1 because $y_j\le 7/2$, whence
  $3(r_j-y_j)>32$, and $3r'_j+1<64C$.
* At $r_j=11$, it can be 0 or 1. This is the intermediate tick of
  $B_3$, where $h_j$ is even. Reading its first zero sends both
  carries to 0 with no mark, giving the same mask in either case.

The correction at each tick is consequently multiplied by $C$.
The ordinary affine branch sends $y_j$ to $y_{j+1}$, so the
corrected branch sends $x'_j$ to $y_{j+1}+C(x_{j+1}-y_{j+1})=x'_{j+1}$.
This proves the claim for every specified $t$. Such exponents include
all multiples of the multiplicative order of 2 modulo $D$.
For any fixed $u$, once $t\ge u$ we have $x'_j\equiv y_j\pmod{2^u}$.
These are sufficient cutoffs. We make no claim that they are necessary.

## A closed formula and a count

For $I^{s-6}B$, only two $E_i$ are nonzero. Expanding gives

$$
A_0=z^{s-6}(1+z)^5+z^{s-3}(1+z)
    =z^{s-6}(1+z+z^3+z^5).
$$

Putting its coefficients on even wires gives the following seed at
$k=5$ and rational point at the same position:

$$x_0=1+32\cdot1093\cdot4^{s-6},\qquad
y_0=\frac{77\cdot4^s/128-3^s}{4^s-3^s}.$$

The formula for $y_0$ follows by applying the whole word to 1 and
using the slope $3^s/4^s$. The parity word is $w_s$ and has exactly
one cyclic occurrence of $111$, so it cannot be a repetition.
For $s=8$, we obtain $x_0=559617$, $y_0=32863/58975$ and $k=5+420j$.

For the exponential count take $s=8b$ with $b\ge2$ a power of two.
Each of $b$ consecutive blocks independently chooses $I^8$ or $I^2B$.
They give the 16-bit parity strings
`1010101010101010` and `1010101011101000`. Every nonprimitive string
of this power-of-two length repeats its first half, and conversely.
Exactly $2^{b/2}$ of the $2^b$ choices do that. Every remaining string
contains $111$, which occurs only at offset 8 modulo 16, counting
from zero. Thus a cyclic rotation identifying two of our strings must
be by whole blocks. Every primitive string has $b$ distinct block
rotations, proving the stated count. A shorter integer or rational
period would force a shorter parity period, so the least period is
exactly $2s$.

## Reproducing the first examples

This Python 3 check uses the original carry table and verifies the
closed seed for four periods and the first moved cutoff for period 16.

~~~python
def switched(x, k):
    if x % 2 == 0:
        return x // 2
    carry, out = 2, 0
    for i in range(1, x.bit_length() + 2):
        b = (x >> i) & 1
        out |= ((carry + b) % 2) << (i-1)
        if b == 0:
            carry = max(0, carry-1)
        else:
            carry = 1 if i < k and carry == 0 else 2
    return out

for s in (8, 16, 32, 64):
    x = 1 + 32*1093*4**(s-6)
    d = 4**s - 3**s
    a = 77*4**s//128 - 3**s
    for t in ([0, 420] if s == 8 else [0]):
        assert pow(2, t, d) == 1
        start = ((1 << t)*(d*x-a) + a)//d
        u = start
        for i, bit in enumerate('10'*(s-4) + '11101000'):
            assert (not i or u != start) and u % 2 == int(bit)
            assert u >= 1 << (5+t)
            u = switched(u, 5+t)
        assert u == start
        print(5+t, 2*s, start.bit_length())
~~~
