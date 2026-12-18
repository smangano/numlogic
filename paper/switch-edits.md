# A restriction on extending a sparse program

15 December 2026. In the [movable-bit construction](switch-movable.md)
one can fill selected positions by adding new digits. Can one also
approach the four-tick target at the **end** of successively longer
programs by changing only a few of the latest digits?

Here is a paper argument for ordinary shortcut steps on finite sparse
integers. It applies to the case called $V=0$ in
[Claude's delayed coverage experiment](../claude/fourier/switch/cover2.py). It also applies to the initial part of the low graph whenever
the requested parities still lie within its first k ticks after writing
the sparse residue. An arbitrary walk in the graph need not have this
form.

Write $D(e)=\sum_i e_i4^i$ for a string of digits $e_i$ in $\{0,1\}$,
least significant first. Put $y=-19/11$. Aim to build strings of
strictly increasing lengths $t_j$ such that
$T^{2t_j}(2D(e^{(j)}))\equiv y\pmod{2^j}$.
Suppose the increments are bounded by a fixed constant, and that
only the last $C$ digits of the older string may change when appending
new digits. These requirements are incompatible. This leaves
open redesigning each whole word or allowing the number of added or
rewritten digits to grow.

Discard a finite initial segment and freeze the first $s_j=t_j-C$
digits. These frozen prefixes are nested. Let $A_j$ be the result of
applying $2s_j$ steps to twice the integer given by the frozen prefix,
and $h_j$ the odd count. Then $0\le A_j\le 3^{h_j}$. Indeed the initial
value is less than $(2/3)4^{s_j}$. In the affine numerator each
odd tick at time $i$ contributes at most $2^i3^{h_j-1}$, so all
constant terms sum to at most $3^{h_j}(4^{s_j}-1)/3$. Divide by
$4^{s_j}$.

Let $d_j$ encode the newest $C$ digits. Adding them changes the value
after $2s_j$ ticks to $A_j+2\cdot3^{h_j}d_j$. Pull the target $y$
back through the remaining $2C$ branch choices. The result $z_j$ is
one of a fixed finite set of negative rationals with odd denominators.
An inverse branch is $y\mapsto 2y$ or $y\mapsto (2y-1)/3$,
so reversing these steps preserves agreement modulo $2^j$.
Consequently

$$E_j=A_j+2\cdot3^{h_j}d_j-z_j>0,\qquad v_2(E_j)\ge j.$$

Since $E_j$ is bounded by a constant times $3^{h_j}$ and has bounded
denominator, $j\le v_2(E_j)\le c+2h_j$ for a fixed $c$. Thus $h_j$
is bounded above and below by positive constant multiples of $j$
for all sufficiently large $j$, using $h_j\le 2s_j=O(j)$ for the upper bound.

For a gap $l=s_{j+1}-s_j$, let $D$ be the newly frozen block.
Write $u=h_{j+1}-h_j$. With $B$ the affine numerator of the intervening
$2l$ ticks, we have

$$4^l E_{j+1}=3^u E_j+R+2\cdot3^{h_{j+1}}F,$$

where $R=3^u z_j+B-4^l z_{j+1}$ and
$F=D-d_j+4^l d_{j+1}$. The pairs $(R,F)$ form a finite set.
The last two terms sum to zero modulo $2^j$.

When $F=0$, necessarily $R=0$ for large $j$. Then the valuation of
the error drops by $2l$. Therefore every interval $[j,Mj]$ contains
a nonzero $F$ for a fixed sufficiently large $M$, by the upper
bound on $v_2(E_j)$.

Choose more disjoint intervals of this form than there are possible
pairs $(R,F)$, starting at $j,Lj,L^2j,\ldots$, for $L$ a sufficiently
large fixed integer. Since $h_i$ has linear upper and lower bounds,
the selected $h_{i+1}$ strictly increase. Two chosen indices $a<b$
have the same $(R,F)$ with $F\ne0$. Subtraction gives

$$a\le 1+v_2(F)+v_2(3^{h_{b+1}-h_{a+1}}-1).$$

For $d>0$ repeated squaring gives $v_2(3^d-1)\le 2+\log_2 d$.
The difference in exponents is $O(j)$, while $a\ge j$, a contradiction.
