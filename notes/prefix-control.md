# What can the low bits do to unknown high bits?

**Question.** Can one fixed part of a Collatz seed direct an operation on
the rest of the seed, without knowing its value? We can count exactly
which operations are possible, how many low bits suffice to select them
up to an additive linear term, and how many remain distinguishable when
we read a single bit later.

The experiment is about functions across inputs. It says nothing yet
about whether one trajectory can perform a sequence of independently
chosen operations. In particular it gives no descent bound, universality
test or lower bound on proof length.

[Tests against other odd multipliers](../claude/review/checks/prefix_control_nulls.py)
show why matching these counts is a weak comparison of machines.
The [direct translation theorem](recoding-cost.md) asks how much
memory is needed to match their prefixes while preserving every tick.

## A four-bit example

Use shortcut Collatz $T$, with $T(2u)=u$ and $T(2u+1)=3u+2$. Reserve
the lowest four bits for 0111. Call their numerical value $p=7$. The
scanner reads them in the order 1, 1, 1, 0. Put any number $z$ above them.

$$
7+16z \to 11+24z \to 17+36z \to 26+54z \to 13+27z.
$$

So the lowest three output bits give $5+3z\bmod 8$.

| Input high block $z$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Low three bits after four ticks, in decimal | 5 | 0 | 3 | 6 | 1 | 4 | 7 | 2 |

The low block selects the **entire row**. Choosing the low block
separately for each column would be a much easier task.

## Exact control with a prefix

A prefix means the first $k$ bits *read*, so the input is $p+2^k z$
with $0\le p<2^k$. Zeros are allowed at either end. The prefix and data
are supplied together at the start. We make no changes during execution.
Throughout we count a shortcut as one tick and allow the integer to grow.

Fix $h\ge3$, put $H=2^h$ and $P=2^{h-2}$. Let $K_T(h)$ be the smallest
common prefix length at which all operations achievable at any length
can be selected. Different operations can use different prefixes of
that length. Extra low zeros buy extra time by exact halving.

**Theorem 1.** The attainable maps on $h$ data bits are exactly

$$
z\longmapsto 3^t z + b \pmod H,\qquad 0\le t<P,\quad 0\le b<H.
$$

There are $PH=2^{2h-2}$ maps. Write $t_0$ for the largest integer with
$3^{t_0}<H$ and $m$ for the smallest with $3^m\ge 2H$. Then

$$
P+t_0 \le K_T(h)\le P+4m-1.
$$

Thus $K_T(h)=2^{h-2}+\Theta(h)$. For example, to make the full family
available on **16 data bits**, the minimum length is between **16,394
and 16,427 bits**. This is the cost of making every choice available.
Some individual choices are cheap.

**Necessity.** Let $s$ count the odd ticks among the first $k$ from
$p$. The standard [affine lift](../lean/CollatzDescent.lean) gives

$$
T^k(p+2^k z)=A+3^s z,\qquad A=T^k(p)<3^s.
$$

The [offset bound](../lean/CollatzDigitEnvelope.lean) uses $p<2^k$.
The [order of three](../lean/CollatzControlOrder.lean) modulo $H$ is $P$.
Values at 0 and 1 recover the offset and slope. For the particular
target $3^{t_0}z+H-1$, the offset must be at least $H-1$, forcing
$s>t_0$. The slope forces $s\equiv t_0\bmod P$, so $k\ge s\ge t_0+P$.

**Construction.** Fix $t,b$. Choose $0\le r<P$ with $m+r\equiv t\bmod P$.
Choose $1\le B\le 2H$ such that

$$
3^r B-1\equiv b\bmod H,\qquad 2^r B-1\not\equiv0\bmod3.
$$

The first condition gives two representatives exactly $H$ apart in
this interval. At most one fails the second. Put $y=2^rB-1>0$.
We want $m$ odd steps en route to $y$, followed by $r$ consecutive odd
steps producing $3^r B-1$.

Working backwards from a positive $y$ prime to three, choose
$j=1,2,3,4$ so that $2^j y$ is 4 or 7 modulo 9. The least choices for
$y\bmod 9=1,2,4,5,7,8$ are respectively $2,1,2,3,4,1$. Then
$x=(2^j y-1)/3$ is odd, positive and prime to three. It reaches $y$ by
one odd tick and $j-1$ halvings. Repeat $m$ times. The resulting $p$
reaches the original $y$ in $n\le4m$ ticks and satisfies

$$
3^m p\le 2^n y < 2^{n+r}3^m.
$$

So $p$ really fits in the $n+r$ bits it uses. The final odd run supplies
the target offset and exponent. Prepending zero ticks by multiplying
$p$ by $2^{K-n-r}$ works for any $K\ge4m+P-1$ and preserves the action
on every $z$. See [the inverse blocks](../lean/CollatzControlInverse.lean)
and [the formal bounds](../lean/CollatzPrefixControl.lean).

## Reading just one bit later

Now wait $d\ge2$ additional ticks and observe only parity. The output
as a function of $z$ is

$$
R_{k,p,d}(z)=T^{k+d}(p+2^kz)\bmod 2.
$$

**Theorem 2.** Over all $k,p$ there are exactly $4^d$ distinct Boolean
functions on the $d+1$ low bits of $z$. A common $k$ as in Theorem 1 with
$h=d+1$ already attains this number. No longer prefix adds a function.

Equivalently, suppose Alice sees $k,p$ and Bob sees $z$. Both know $d$.
Alice sends one fixed-length binary message, then Bob must compute the
answer for any $z$ without further contact. **Exactly $2d$ bits are
necessary and sufficient** in the worst case. Alice sends the $d-1$
bits of the odd count modulo $2^{d-1}$ and the $d+1$ bits of the offset
modulo $2^{d+1}$. Different rows must have different messages because
some column separates them. This is a deterministic, exact, one-way
communication bound. One run still returns just one bit.

For $d=2$, there are 16 possible tables on eight inputs, out of 256
arbitrary Boolean tables. More generally, if we ask to realize **all**
Boolean functions on $u$ bits at one fixed delay $d\ge2$, restriction
of the data domain can only reduce the count. Thus $2^{2^u}\le4^d$
is necessary, or $d\ge2^{u-1}$. This gives no sufficient delay.

**Proof of the exact count.** Write $M=2^{d+1}$ and $f(x)=T^d(x)\bmod2$.
The affine lift at $d$ gives
$f(x+M)=f(x)$ and $f(x+M/2)=1-f(x)$. Theorem 1 gives $4^d$ affine
permutations modulo $M$. It remains to prove that composing with $f$
does not identify two of them.

The permutations form a group of order a power of two. If two different
ones gave the same function, their quotient would preserve $f$. Repeated
squaring would give a nonidentity permutation preserving $f$ whose square
is the identity. Write it as $x\mapsto ax+b$.
Then $a^2=1$ and $(a+1)b=0$ modulo $M$.

* A nonzero translation of order two adds $M/2$, which flips $f$.
* For $M\ge16$ the only possible slope other than 1 is $1+M/2$.
  Indeed the powers of three form a cyclic group, and the halfway
  power is 1 modulo $M/2$ but not modulo $M$. Now $b$ must be 0 or
  $M/2$. On one parity class the permutation adds $M/2$.
* For $M=8$ the remaining slope is 3 and $b$ is even. Solve
  $2x+b=4\bmod 8$ to find an input displaced by half the modulus.

Each possibility contradicts preservation of $f$. This last argument
works for **any** Boolean observable with the half-period flip.
[Lean checks the symmetry lemma](../lean/CollatzControlSymmetry.lean)
and [its application to the delayed output](../lean/CollatzDelayedControl.lean).
The counts and communication interpretation follow on paper by counting
the two finite indices.

## Controls and limitations

### The convergent Gray map

The [packed Gray map](exhaustion-languages.md) $G$ halves even inputs.
On odd inputs it XORs the number with its right shift. It admits every
finite parity word and every positive seed reaches 1. Here bits are
coefficients of a polynomial in $X$ over the field of two elements.
Right shift drops the constant term and divides the rest by $X$.

[Paper argument] For $k$ ticks and $s$ odd inputs, the action on $z$ is

$$
z\longmapsto (1+X)^s z + A \pmod {X^h}.
$$

Indeed, at each tick the difference between the two inputs in this
polynomial representation has a factor $X$ until the last step. A
halving divides that difference by $X$, while an odd step also multiplies
it by $1+X$. The multiplier has order $Q$, the least power of two at
least $h$, since $(1+X)^{2^j}=1+X^{2^j}$.

Choose the desired exponent class among $h+2,\ldots,h+1+Q$.
For that $s$ any $h$ low offset bits can be completed to an $s$-bit word
of odd weight by setting the top bit and adjusting one spare bit. The
[existing inverse construction](exhaustion-languages.md#the-alternative-machine)
realizes that offset at exhaustion within $2s-1$ ticks. Low zeros again
pad to a common length. Evaluation at 0 and 1 separates coefficients.
There are exactly $2^h Q$ actions, with
$h\le K_G(h)\le 2(h+1+Q)-1$. The lower bound follows by counting prefixes.
Thus the Gray map has linear cost for its full family, while Collatz has
exponential cost for its different, ultimately larger family.

### A single tape head

[Paper argument] Place the $k$ prefix bits in cells 0 through $k-1$ and
the $d+1$ data bits in cells $k$ through $k+d$, low bit first. Use a
fixed deterministic machine with $q$ states, one head starting at cell 0,
and ordinary local writes and moves of at most one cell per tick. Read
a fixed Boolean function of its state and scanned symbol after $k+d$
moves. The tape outside the input is blank. A halted state can be frozen.

Every Collatz response flips when the last data bit alone is changed.
A tape computation with that property must reach cell $k+d$ on every
input, since otherwise toggling that cell would go undetected. It must
therefore move right every time. At cell $k$ the control state is the
only prefix information it can still use. At most $q$ such tables are
possible across all prefixes. Representing every Collatz table at this
deadline would require $q\ge4^d$.

Even without the flip condition, first arrival at cell $k$ leaves
$j\le d$ moves. The state and at most $j$ neighboring cells on the left
suffice to predict the response given the data. On a binary tape this
gives at most $2+q(2^{d+1}-1)$ rows across all prefixes and lengths,
including two constants for computations that never arrive by the deadline.

A shortcut acts on a whole integer while a head move visits one cell.
**The comparison measures a deadline and an input layout.** A tape
machine with time to revisit the prefix is a different experiment.
Busy Beaver also varies the machine and starts with a blank tape.
These bounds place no restriction on unrestricted simulations or the
proof length for a Busy Beaver value.

### Changing the clock

[Paper argument] For any scanner $F$ that loses at most one bit of
low-bit agreement per tick, slow it by using $H(2x)=2x+1$ and
$H(2x+1)=2F(x)$. With $k\ge1$ prefix bits the phase is fixed.
The payloads agree on $k-1$ bits and have made at most $\lceil k/2\rceil$
updates after $k$ physical ticks. Counting the phase, at least
$\lfloor k/2\rfloor$ output bits are independent of the data.
Thus every map on $h$ low output bits is constant for $k\ge2h$ under
this clock, even when $F$ simulates a complicated machine.

At $2(k-1)$ ticks, discard the phase. The result is exactly
$F^{k-1}(\lfloor p/2\rfloor+2^{k-1}z)$, recovering the original test.
A low count under an arbitrary clock is poor evidence of weak computation.

## Relation to earlier work

* [Bartholdi and Šunić, Propositions 1 and 3](https://arxiv.org/pdf/math/0603032#page=7)
  describe the underlying polynomial and integer actions via automata.
  Generating a group allows formal products and inverses. The construction
  above supplies one actual low input word with a bounded number of ticks.
* [Monks et al., Theorem 3.1](https://arxiv.org/pdf/1204.3904#page=5)
  study permutations generated by the two Collatz branches for moduli
  coprime to six. Here the modulus is a power of two and the data enter
  above the branch-determining bits.
* [Stérin and Woods, Lemma 35](https://arxiv.org/pdf/2007.06979#page=18)
  read the minimal seed and endpoint from a finite parity vector.
  Our [earlier exhaustion calculation](boolean-exhaustion.md) describes
  the possible offsets. Here we prescribe both multiplier and offset
  and bound their simultaneous cost.
* [Hennie, p. 557](https://www.eecs.tufts.edu/~aloupis/comp260/lectures/hennie-1965.pdf#page=5)
  tracks machine states across tape boundaries.
  [Goles et al.](https://arxiv.org/pdf/0912.1777) use communication
  complexity to study simulations between cellular automata, including
  changes of space and time scale. Our bound concerns a single specified
  cut and makes no claim of invariance under general changes of encoding.

The search found related constructions. Priority for the common-length
bounds and delayed table count remains unverified.

## Reproduction

Run **python3 -B experiments/CollatzPrefixControl.py** from the repository root.
The script enumerates exact offset states before modular reduction for
the following minima. It cross-checks the three-bit minima directly
against all data words at the last failing and first successful lengths.

| Data bits | Collatz lower and upper | Exact Collatz minimum | Exact Gray minimum |
|---:|---:|---:|---:|
| 3 | 3 to 13 | 8 | 10 |
| 4 | 6 to 19 | 9 | 11 |
| 5 | 11 to 23 | 13 | 16 |

The script also tests every constructed target on all data at widths
3 through 7 and 500 further samples at widths 8 through 12. It checks
the delayed truth tables directly over all affine pairs for delays
2 through 7. These counts corroborate the proofs.

Build the Lean 4.29 modules in a fresh directory and inspect the axioms
of the key theorems from the repository root.

~~~sh
(
  set -e
  export LEAN_PATH="$(mktemp -d)"
  for module in CollatzDescent CollatzRunDescent CollatzDigitEnvelope \
      CollatzControlInverse CollatzControlOrder CollatzPrefixControl \
      CollatzControlSymmetry CollatzDelayedControl
  do
    lean -o "$LEAN_PATH/$module.olean" "$module.lean"
  done
  cat > "$LEAN_PATH/Audit.lean" <<'EOF'
import CollatzDelayedControl
#print axioms BooleanMachine.control_inverse
#print axioms BooleanMachine.three_period
#print axioms BooleanMachine.control_upper
#print axioms BooleanMachine.control_lower
#print axioms BooleanMachine.no_affine_symmetry
#print axioms BooleanMachine.delayed_encoding
#print axioms BooleanMachine.delayed_exact_block
#print axioms BooleanMachine.delayed_realization
EOF
  lean "$LEAN_PATH/Audit.lean"
)
~~~
