# Can one sequence of A and B empty every single-one window?

**The all-width question remains open.** There is a useful change of
quantifiers. At each fixed width, if each encounter has some successful
sequence, there is one finite sequence that works for all encounters at
that width. A particular seven-letter sequence works at widths 5 through
57 and fails at 58. The failure gives a way to test which part of an
argument about extending the machine to another bit breaks down.

These are results for the controlled low graph of the carry-switch
family. Emptying the window and [reaching residue zero](switch-home-zero.md)
are separate problems. No bound on path credit is assumed.

## Which choices are available?

Put $Q=2^k$, $k\ge5$, $r=\lfloor k/2\rfloor$ and
$L=\lceil k/2\rceil$. Write $T$ for the shortcut Collatz map and
$P_i(x)$ for the parity of $T^i(x)$. A pair consists of two ticks. Add
$aQ/2$ after the first application of $T$, with $a$ zero or one, and
reduce modulo $Q$ after each tick. The guard $G(x)$ forces $a=1$ at an
odd input with $3x+1\ge2Q$.

The observed window is $(P_0,P_2,\ldots,P_{k-2})$ for even $k$ and
$(G,P_1,P_3,\ldots,P_{k-2})$ for odd $k$. Its sum is $F$. The ordinary
policy chooses $a=P_k(x)$ unless forced. From $F=1$ this policy empties
the window or rotates the sole one to slot 1, numbering from zero.
Call the latter window $010\ldots0$ an encounter.

The [encounter test](switch-encounters.md) asks whether the ordinary
successor $Y$ is forced and $P_k(Y)=0$. A failed test lets us empty the
window within two pairs. If it passes, we have two moves to another
encounter.

* **A** takes $L$ ordinary pairs.
* **B** changes the first control and then takes $L-2$ ordinary pairs.

Test again at the new encounter. A word succeeds when some test fails,
including the one at the end. Stop at the first such failure and finish
with the ordinary policy. The cap is two for even widths and one for odd
widths. The cap counts ones in the window. Other odd ticks do occur.

## A common word exists exactly when there is no trap

[Lean proof](../lean/SmallMachineReturnWord.lean), especially
`simultaneous`, `equivalent` and `sufficient`.

At a fixed width the following statements are equivalent.

1. For each encounter, some finite word succeeds.
2. One finite word succeeds from every encounter.
3. There is no nonempty set of passing encounters closed under both A and B.

For 1 to imply 2, enumerate the finitely many possible starts. Suppose a
word has already succeeded on the first several starts. Apply it to the
next start. If that start still survives, append a word that succeeds
from its **current** encounter. Appending letters never undoes an earlier
success. Induction gives a common word. This proof does not prescribe
a length independent of width.

A closed set prevents any word from working on any member. Conversely,
the encounters that survive every word form a closed set, since one
may prefix any word with either A or B. In Lean, `alive` shows that a
passing test at a residue with $F\le1$ implies the two required odd
parities and $F=1$. The theorems `alternate` and `step` keep the
induction inside this domain.

Thus a counterexample would have to be able to follow **every finite
instruction sequence**. In particular a closed set must contain cycles
of A alone and B alone, possibly different cycles. Finding one cycle
under one policy is insufficient.

## An optimal common word for a finite range

[Exhaustive computation](../claude/machines/switch_encounters.cpp).
From the 27,344,297 passing encounters across widths 5–54, count those
that still pass every test along the chosen prefix.

| Word or length | Result across widths 5–54 |
|---|---:|
| A | 2,481,158 survivors |
| B | 2,481,079 survivors |
| Each of the 64 words of length six | At least one survivor each |
| Words of length seven with no survivor | 66 of 128 |
| AAAAAAB | 0 survivors |
| BBBBBBA | 0 survivors |

A separate exhaustive run of AAAAAAB also found no survivor at widths
55, 56 or 57. Therefore the shortest word shared by the **whole range
5–57** has length seven. This does not imply that any individual start
needs seven moves. Through width 54, a word chosen separately for each
start needs at most three.

At width 58, start $23086324494543814$ survives AAAAAAB, ending at
$68217669304338278$. Taking B **first** reaches a failed test immediately.
At width 70, start $314649945869779520782$ is fixed by B. It survives
$B^n A$ for every $n\ge0$, yet both AA and AB succeed. The same happens
at width 90 from $309715541224408312661403822$.
[Lean verifies these examples](../lean/SmallMachineReturnExamples.lean)
including the unbounded assertion about $B^n A$ at width 70.
The exhaustive range checks are outside Lean.

## A simultaneous restriction on both returns

The [arithmetic of the two branches](../lean/SmallMachineReturnFork.lean)
and [the congruence tests](../lean/SmallMachineReturnSieve.lean) are in Lean.
Assume the current test and both next tests pass. Put $d=2^{k-3}$ and
$z=T(x)\bmod (4d)$. The two possible middle residues are $z$ and
$z+4d$. Both $z$ and $T(z)$ are odd. Let $Y'$ be the successor under
the changed first control. The guard at $Y$ leaves just two ranges.

| Range | Condition | $Y$ | $Y'$ |
|---|---|---|---|
| Low | $3z+1<4d$ | $T(z)+6d$ | $T(z)$ |
| High | $9z+5\ge32d$ | $T(z)$ | $T(z)-2d$ |

Write $t=T^2(z)$ and $H=T^{k-3}(t)$. Let $m$ count odd inputs in these
$k-3$ ticks, so $D=3^m$ is their multiplier before dividing by $d$.
These inputs have the parities $P_3(x),\ldots,P_{k-1}(x)$. Thus among
the original $k$ ticks there are $P_0(x)+2+m$ odd inputs.

Now apply $T^{k-3}$ to $T(Y)$, $T(Y')$ and the middle residue of the
forced pair beginning at $Y$. Denote the results by $V,W,U$ respectively.
Adding an integer multiple of $d$ to the starting value preserves
these $k-3$ parities and adds the same multiple of $D$ to the endpoint.
The resulting identities are

| Range | $V$ | $W$ | $U$ |
|---|---|---|---|
| Low | $H+9D$ | $H$ | $V-4D$ |
| High | $H$ | $H-3D$ | $V-4D$ |

The ordinary first control appends zero and the next test requires
$P_k(Y)=0$, so $P_0(V)=P_2(V)=0$. The two children add restrictions
at different offsets because B is one pair shorter.

* At even width A needs $P_1(V)=1$ and B needs $P_{k-1}(x)=1$.
  The last odd tick implies $H\equiv2\pmod3$.
* At odd width A needs $P_3(U)=1$ and B needs $P_1(W)=1$.
  Here $t\equiv2\pmod3$ and every pair from $t$ starts even.
  Its two possible outputs are $t/4$ and $(3t+2)/4$, both preserving
  this residue. Thus $H\equiv2\pmod3$ here too.

Combining the conditions gives the following table. Entries are the
**only possible residues of $H$** for each parity of the width, range
and value of $m\bmod4$.

| Width and range | Modulus | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|---:|
| Even, low | 24 | 17 | 23 | 17 | 23 |
| Even, high | 24 | 2 | 2 | 2 | 2 |
| Odd, low | 48 | 23 | 47 | 47 | 23 |
| Odd, high | 48 | 2 | 8 | 2 | 8 |

At odd width, [the pairwise affine bound](../lean/SmallMachineReturnDigits.lean)
gives $Dt\le dH<Dt+2d$. Since $4t=9z+5$, we obtain $H<3D+2$ in the low
range and $8D\le H<9D+2$ in the high range. The table then forces
$m\ge3$ and $m\ge4$ respectively. In particular, **at least five
odd inputs after the first tick** are necessary in the low range and
six in the high range.

At even width, [the sparse case](../lean/SmallMachineReturnEven.lean) has
a different conclusion. Suppose there are at most three odd ticks
in the first $k$. The first two odd positions are 1 and 2. The required
last one leaves no other odd ticks. Thus $t=2^{k-4}u$ with $u$ odd
and $u\le18$, and $H=(3u+1)/2$. The table and the two ranges leave
only $u=17$, $H=26$ and

$$
18x+20=17Q.
$$

Here the entire B move simplifies. The first three pairs reach
$(11Q-8)/24$, $3Q/32$, and $35Q/128$ in turn. All remaining pairs
divide by four until the endpoint **70**, independent of width.
Indeed $P_j(70)=0$ at every even $j\ge8$, as follows by reaching 2
after ten ticks and using its period. The ordinary successor of 70 is
53, which is free. Thus B cannot pass its next test. This contradiction
proves that **every even-width encounter with at most three odd inputs
escapes in at most one move**, including the possibility of an immediate
failed test.

## What is still possible?

Two further arguments address the global problem.

* A [fixed-point search using the odd count](switch-fixed.md) covers
  every even width with at most 20 odd inputs per fixed move. Its
  computer-assisted classification excludes all ten resulting fixed
  encounters from a closed set.
* A [base-four digit and differencing argument](switch-differencing.md)
  shows on paper that any two successive moves require at least
  $(1-o(1))\log_3 k\,\log_2\log_3 k$ odd ticks as $k$ grows.
  The same lower bound holds per $k$ ticks on average on a cycle.
  This rules out extending a trap by maintaining a bounded number
  of odd ticks, even on cycles of growing length.

Neither argument excludes a set with longer cycles and many odd inputs.
A proof must rule out simultaneous closure despite the allowed growth
of the unobserved parities. Neither a cycle under B nor a start that
survives a prescribed word is such a counterexample.

## Reproduction

Run from the repository root. The fixed-point note gives separate
instructions for its search.

```sh
python3 -B claude/machines/audit_return_words.py
c++ -O3 -std=c++17 claude/machines/switch_encounters.cpp -o /tmp/encounters
/tmp/encounters 5 54 --words 10 > /tmp/words.txt
python3 -B claude/machines/audit_return_words.py --replay /tmp/words.txt
/tmp/encounters 55 60 --probe AAAAAAB
```

The word table lists each prefix, its survivor count and one witness
when nonempty. The replay checks the witnesses with direct integer
iteration, including a witness for every word of length six. The
exhaustive zero counts rely on the C++ enumeration. The probe stops
at the first width and example where the specified word fails.
