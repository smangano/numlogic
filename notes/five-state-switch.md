# How much of the Collatz rule can a machine copy and still have a seven-cycle?

The [two five-state machines](small-machine-minimal.md) differ in one
transition. The [convergence proof](five-state-convergence.md) for the
alternative $U$ suggests moving that transition up the binary word.

**Result.** For every $k=9+23j$ with $j\ge0$, there is a machine $H_k$
that agrees with shortcut Collatz $T$ on all inputs below $2^k$ and on
the low $k$ output bits of **every** input, yet has a positive cycle of
least period seven. Each machine needs a counter up to the switch
position in this construction. The five-state classification still
applies to the two endpoints.

The [literature review](five-state-prior-art.md#the-seven-cycle-has-a-known-rational-counterpart)
identifies the rational Collatz cycle behind these integers and compares
the switch with earlier experiments that limited how far a carry travels.
The [general classification](switch-classification.md) proves that these
are the only positions for this seven-cycle and gives a finite test for
every rational cycle.

## Where the rule changes

Number bits from the right starting at zero. Halve even inputs. On an
odd input drop bit zero and start with carry 2, as usual. Read bits
$1,\ldots,k-1$ with the Collatz carry rule. Starting at bit $k$, keep
the incoming carry and use the alternative rule for the rest of the
word. The only choice that changes is what happens on reading a one
in carry zero. Collatz sets the carry to 1 and the alternative sets it
to 2. Both emit the same bit at that position.

Here is the arithmetic definition used in [Lean](../lean/SmallMachineSwitch.lean).
Put $Q=2^k$ with $k\ge1$ and write an odd input as $x=Qh+r$, $0<r<Q$.
The low part of the odd input contributes $(3r+1)/2$ before truncating
to $k-1$ output bits. The carry into the high part is therefore

$$c=\left\lfloor\frac{3r+1}{Q}\right\rfloor\in\{0,1,2\}.$$

The [carry formula](../lean/SmallMachineFiveArithmetic.lean) gives
$3h+c+2M(c,h)$ for the alternative scan of the high part, where $M$
is the mask of input ones read in carry zero during that scan. These
output digits start at weight $Q/2$. Consequently

$$H_k(x)=T(x)+Q M(c,h).$$

This explains both kinds of agreement. It also gives $H_1=U$.
For $Q\le x<2Q$ there is just one high bit. The correction is $Q$
if $3(x-Q)+1<Q$, and zero otherwise.

## A cycle with just one changed step

For $k=9$ the cutoff is $512$. The cycle is

$$263\to395\to593\to1402\to701\to1052\to526\to263.$$

Only the step at 593 changes. The remainder there is 81, so
$3\cdot81+1=244<512$. The usual output 890 gains 512. At 701 the
remainder is 189, so $3\cdot189+1=568\ge512$ and the step is unchanged.

Where did the modulus 47 come from? Follow the parity pattern
odd, odd, odd, even, odd, even, even from a variable start $a$.
The seven shortcut steps would give $(81a+73)/128$. Adding $Q$
after the third step changes the final value by $3Q/16$, since the
remaining four steps include one tripling. Closing the cycle requires

$$47a=73+24Q.$$

With $Q$ removed, $47$ does not divide $73$. This particular parity
pattern cannot close under shortcut Collatz. With the correction, the
divisibility condition selects the switch positions below.

To repeat the construction, $2^{23}=1+47\cdot178481$ implies that
$2^{9+23j}\equiv42\pmod{94}$ for every $j\ge0$. Write $Q=94m+42$.
The seven successive inputs and their corrections are

| Input | Correction added to $T$ |
|---|---:|
| $48m+23$ | 0 |
| $72m+35$ | 0 |
| $108m+53$ | $Q$ |
| $256m+122$ | 0 |
| $128m+61$ | 0 |
| $192m+92$ | 0 |
| $96m+46$ | 0 |

The first two odd inputs are below $Q$. The third and fifth entries are
the two odd inputs with one high bit. Their carry tests compare $42m+34$
and $102m+58$, respectively, to $94m+42$. Only the former is smaller.
Substitution gives each next row and returns the last row to the first.
The seven entries are distinct.

## What this rules out

Fix a seed width $b$ and any observation time $t$. Since $T(x)\le2x$,
all iterates up to time $t$ of all seeds below $2^b$ stay below $2^{b+t}$.
Taking a listed $k\ge b+t$ makes the entire experiment identical in the
two machines. The seven-cycle still exists. Its smallest member grows
with $k$, so this argument supplies no cycle for $T$.

The result isolates a limitation of finite agreement across machines.
A useful next question is which other short periodic trajectories can be
classified by specifying the steps where a carry changes. Each proposed
pattern gives an affine equation for the seed, followed by tests that the
bits actually produce those carries.

## How large must the change be?

**Paper proof.** For $k\ge3$, every positive cycle of $H_k$ that uses a
changed step contains an odd $x$ with $H_k(x)>\tfrac43 T(x)$.

Write $D(x)=H_k(x)-T(x)$. It is zero on even inputs. On odd inputs
its ones are a subset of the ones of $x$ at positions $k$ and higher,
by the mask formula. For an odd $x\ge Q$, reading its top one resets
the carry to 2. Two more zero inputs then emit 0 and 1, so its binary
length increases by exactly one. Put $R(x)=x/2^{\lfloor\log_2 x\rfloor}$,
so $1\le R(x)<2$.
Halving an even input leaves $R$ unchanged. An odd step at or above the
cutoff multiplies $R$ by $H_k(x)/(2x)$.

**A cycle staying at or above the cutoff.** Some odd step must have
$H_k(x)\ge 2x$, since $R$ returns to its initial value and there is at
least one odd step. Equality would give $x=2D(x)+1$. But $D(x)$ is
positive and even, and its lowest set bit is absent from $2D(x)+1$.
This contradicts the subset property. Thus $H_k(x)>2x$, so
$D(x)\ge(x+1)/2>T(x)/3$.

**A cycle crossing the cutoff.** Choose a stretch at or above $Q$
that contains a change. It enters from below at a value $y<3Q/2$,
so $R(y)<3/2$. Before the first change each odd step on this stretch
multiplies $R$ by

$$\frac{3x+1}{4x}\le\frac{25}{32},$$

since $x\ge Q\ge8$. Two such steps would give $R<1$. There is thus
at most one unchanged odd step before the first change. Its input is
at most $3Q/2-1$, so its output is below $9Q/4$. Halvings only reduce
the value. Hence the first changed input $x$ is below $9Q/4$.
If $x<2Q$, its correction is at least $Q$. Otherwise bit $k$ of $x$
is zero, so its correction is at least $2Q$. In both cases
$D(x)>T(x)/3$, as required.

Cycles entirely below $Q$ use only shortcut Collatz steps. The argument
places no restriction on such cycles.

## Verification

[SmallMachineSwitch.lean](../lean/SmallMachineSwitch.lean) checks the arithmetic
rule, the endpoint at $k=1$, both agreement properties, the cycle family
and the finite observation theorem. The explanation of the bit scan above
derives the arithmetic definition. From the repository root run

~~~sh
export LEAN_PATH="$(mktemp -d)"
for s in Slow Pump Regular Toy ToyMinimal Five FiveArithmetic Switch; do
    lean -o "$LEAN_PATH/SmallMachine$s.olean" "SmallMachine$s.lean" || break
done
lean --stdin <<'LEAN'
import SmallMachineSwitch
#print axioms SmallMachineSwitch.first
#print axioms SmallMachineSwitch.below
#print axioms SmallMachineSwitch.low_bits
#print axioms SmallMachineSwitch.seven
#print axioms SmallMachineSwitch.finite_observations
LEAN
~~~
