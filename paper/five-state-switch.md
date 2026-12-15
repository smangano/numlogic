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

## Where the rule changes

Number bits from the right starting at zero. Halve even inputs. On an
odd input drop bit zero and start with carry 2, as usual. Read bits
$1,\ldots,k-1$ with the Collatz carry rule. Starting at bit $k$, keep
the incoming carry and use the alternative rule for the rest of the
word. The only choice that changes is what happens on reading a one
in carry zero. Collatz sets the carry to 1 and the alternative sets it
to 2. Both emit the same bit at that position.

Here is the arithmetic definition used in [Lean](../SmallMachineSwitch.lean).
Put $Q=2^k$ with $k\ge1$ and write an odd input as $x=Qh+r$, $0<r<Q$.
The low part of the odd input contributes $(3r+1)/2$ before truncating
to $k-1$ output bits. The carry into the high part is therefore

$$c=\left\lfloor\frac{3r+1}{Q}\right\rfloor\in\{0,1,2\}.$$

The [carry formula](../SmallMachineFiveArithmetic.lean) gives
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

**Can the largest relative error on a cycle tend to zero?** The example
above adds a correction comparable to the output. Suppose instead that
along a sequence of cycles the minimum member tends to infinity and
$\max_x |H_k(x)-T(x)|/T(x)$ over each cycle tends to zero. The periods
must then tend to infinity. Otherwise take a subsequence of fixed period
$p$ and fixed odd count $s$. Multiplying the successive ratios around
each cycle gives exactly 1. Yet these products tend to $3^s/2^p$, which
cannot equal 1. This observation leaves the growing-period case open.

## Verification

[SmallMachineSwitch.lean](../SmallMachineSwitch.lean) checks the arithmetic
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
