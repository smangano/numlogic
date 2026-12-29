# A Lean proof of the first drop from 1/4 to 3/13 on 1494

Let $w_t$ count the binary digits of the integer at tick $t$, with zero
assigned width zero. For **every nonnegative input and every time**,
[Guarded1494.improvedBound](Bounds.lean) proves

$$
w_t \le \max(w_0,49) + 3 + \frac{3t}{13}.
$$

This formalizes the first refinement in [Claude's earlier SAT and paper
argument, §6](../../../notes/1494-speed.md#6-forbidden-patterns-the-ceiling-from-above).
Lean checks the exclusion directly against the scanner. The proof needs
neither the SAT solver nor an assumption about which inputs eventually
return. The earlier $1/6$ ceiling uses all 91 records and remains stronger
asymptotically. This proof covers the first improvement only.

## What each restriction buys

A **G** tick gains one bit. An **S** tick loses two. Those are the only
two possibilities at positive width, by [dichotomy](../../../lean/SmallMachine1494Top.lean).
The table gives the exact maximum rate in each graph built from allowed
move sequences. Every actual orbit segment in the indicated region gives
a path. Some graph paths might never occur on a single orbit.

| Forbidden moves | Starting width used | Fastest allowed repetition | Graph rate |
|---|---:|---|---:|
| GGGG | 1 | SGGG | 1/4 |
| GGGG and all five [audit recoveries](../groupings-audit/RESULTS.md) | 5 | SGGG | 1/4 |
| GGGG and record 1 | 49 | SGG followed by nine copies of SGGG | 3/13 |

The middle row is a control. The last row needs only two exclusions.
Dropping the other five isolates the contribution of record 1.

**Why the rate changes.** Banning GGGG lets a loss be followed by at
most three gains. Record 1 forbids ten consecutive copies of SGGG.
One way to stay as fast as possible is to shorten one of every ten
copies to SGG. This gives nine bits in $9\cdot4+3=39$ ticks. The
[price inequalities](../../../lean/OELGroupingGuardPrices.lean) prove
the upper bound even for partial blocks and match this cycle exactly.

At scale 13, charge $13m-3$ for a width change $m$. Each G costs 10,
each S refunds 29, and SGGG costs 1. For a remembered suffix of length
$4q+r$ with $0\le r<4$, the price is $q+10r$. Lean checks every allowed
transition and the maximum price 39. The graph allows GGG followed by
nine copies of SGGG, gaining 12 bits in 39 ticks. The excess
$13\cdot12-3\cdot39=39$ explains the three extra bits in the bound.
Both optimality claims apply to this graph. Actual 1494 trajectories
might admit a better bound. At short times the old bound can be tighter.

## Why a starting width works

[Checked.boundFrom](../../../lean/OELGroupingGuarded.lean) extends the
[existing composition theorem](../groupings-composition/README.md).
For a common threshold $W$, it requires four things.

1. Every move starting at width at least $W$ belongs to the checked alphabet.
2. Each forbidden word is impossible **starting** at width at least $W$.
   Its later ticks may cross below $W$. Independent proofs with different
   minimum widths combine at their maximum.
3. One tick from below $W$ cannot jump past $W$.
4. The checked rate $a/b$ is nonnegative, with $b>0$ and scaled allowance $d$.

At the last departure from below $W$, the next width is at most $W$.
Apply the checked price inequalities to the remaining segment. If there
was no such departure, use the whole orbit. The segment may be empty.
Its length is at most $t$, so the nonnegative rate gives

$$
b\bigl(w_t-\max(w_0,W)\bigr) \le at+d.
$$

The threshold contributes once, however many times the orbit crossed it.
Guarding the alphabet matters too. Zero stays at zero. Allowing that
zero change freely in the high-width graph would leave the false
repetition GGG0 with rate 3/4, even with every G/S exclusion in the audit.

## Record 52 has exactly two exceptions

[Record52.lean](Record52.lean) imports the original
[120-state reader](../groupings-expanded/verified/Proof000.lean).
Only group 7 can start SGGGSSGS. A decreasing counter on its input
states proves that no word of five or more bits can finish in that
group. The kernel checks the remaining 16 inputs and both actual traces.

~~~text
12 or 15 → 2 → 7 → 14 → 29 → 5 → 1 → 3 → 0
           S   G    G    G   S   S   G   S
~~~

Thus five is **the smallest sufficient threshold**, improving the supplied
17 for this individual word. The same reader also proves records 7, 21,
22 and 24 and the GGGG exclusion without a width restriction.

## Record 1 needs a different proof

The [23-bit example](../groupings-audit/WidthExample.lean) actually
follows the 40 moves of record 1. [RecordOne.lean](RecordOne.lean)
proves the exclusion from width 49. We make no claim that 49 is minimal.

Keep the top nine bits. At least 40 low bits remain, so the next 40
ticks can each drop a bit below the retained part. Allow the scan to
enter this part in any of its three states at every tick, as in the
[free model, §1](../../../notes/1494-speed.md#1-the-two-models).
The scan of the retained part keeps all its output. Its width therefore
changes by one more than the width of the whole integer.

The [generator](cover.py) shortens a retained prefix whenever the shorter
one still rules out the remaining moves. For example, a leading
`1010` (decimal 10) yields the following first step. The required move is S.

| Incoming state | Raw output of the high scan | Whole width change | Next check |
|---|---|---:|---|
| A | 110 | −2 | Follow 110 |
| B | 111001 | +1 | Wrong move |
| C | 111 | −2 | Follow 111 |

Both matching outputs are in the next layer. Forgetting more low bits
can only increase the number available for future drops. The
[prefix checker](../../../lean/OELGroupingGuardPrefixes.lean) proves
that every real tick is covered, all 256 possible initial nine-bit
prefixes are represented, and no matching path reaches the end.
The [table](RecordOneData.lean) contains 549 entries across 40 layers,
at most 45 in any layer. The generator is outside the trusted proof.

## Reproduce

From the repository root with Python 3.10+ and the pinned Lean toolchain, run

~~~sh
bash orbit-evolution-lab/experiments/groupings-guarded/replay.sh
~~~

The script regenerates the prefix data, compares it byte for byte, rebuilds
the reader and certificates, runs `leanchecker` and checks all six word
identities against the [released fixture](../groupings-audit/fixture.json).
The printed theorem dependencies are `propext` and `Quot.sound`.
All data here are public. This is a formalization of previously studied
cases, outside the retired blind comparison.
