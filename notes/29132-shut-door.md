# A second proof that 29132 cycles, and why it does not transfer

Sal asked whether a different proof of a solved machine might carry over to an
open one. 29132 was the natural first case. It is the only solved table that
keeps every input bit, as all seven open ones do, and its
[first proof](small-machine-families.md#gray-code-solves-29132) depends on the
Gray code. This proof does not mention the Gray code. It is shorter and gives a
better bound, but it fails on all seven open machines, at a step we can name.

## The proof

Write $M_d=2^d-1$ for the word of $d$ ones, and $F$ for one tick of 29132.

1. **One exit.** If $x<M_d$ then $F(x)<2^d$. Only $M_d$ itself can leave the
   $d$-bit range.
2. **The exit has no parent when $d$ is even.** Suppose $F(x)=M_d$ with
   $d\ge1$. The scan has to write $d$ ones and then zeros forever.
   - From state 0 it writes a zero before it can change state, and state 1
     never writes zeros forever on a finite input. So the first input bit,
     whose output is dropped, must be 0, and the block starts in state 1.
   - Writing a one moves state 1 to state 2 and state 2 to state 1. Only state 2
     can go on to write zeros forever. So $d$ is odd.
3. **Conclusion.** For even $d$, an orbit that starts below $M_d$ never reaches
   $M_d$, so it never leaves the $d$-bit range. Every start lies below such an
   $M_d$, so every orbit is bounded and repeats.

[Lean checks it](../lean/SmallMachineShut.lean) with the standard axioms:
`one_exit`, `no_parent`, `width_bound`, `cycles`. An $n$-bit input never exceeds
$n+2$ bits. The first proof gave $2n$.

**It is a falling-score proof after all.** Let $h(x)$ be the width of $x$
rounded up to an even number. Then $h(F(F(x)))\le h(F(x))$ for every $x$ (Lean:
`never_rises`). The score can rise on the first tick, for example at 3 and 15,
and never again. So 29132 is not an example of a bit-keeping table that has no
such score, although its first proof did not use one.

## Where it breaks

| Table | Words below $2^{22}$ that leave the range | Parents of a positive word | Exits with a parent inside the range |
|---|---:|---|---:|
| 29132 | 1 word | 0, 1 or 2 | none at even widths |
| 1494, 14031 | 2/7 | exactly 2 | 1/6 |
| 11286, 23643, 28724 | 1/6 | exactly 1 | 3/4 |
| 1611 | 0.197 | 0, 1 or 2 | 0.51 |
| 20358 | 0.201 | 0, 1 or 2 | 0.50 |

The fractions are measured at width 22. The parent counts for the first five
open tables are Lean theorems ([copy-flip](../lean/SmallMachineParents.lean),
[permutations](../lean/SmallMachinePermutation.lean)).

**Step 2 fails on all seven.** At every width from 7 up, some exit word has a
parent inside the range. Allowing more time does not help. For each $k\le6$, at
every width from 22 up, some word stays inside for $k-1$ ticks and leaves on
tick $k$. This is exact for all widths, not a sample: the $k$ scans in series
have finitely many joint states, so the answer is eventually periodic in the
width ([doors.py](../claude/review/checks/shut-door/doors.py)). The same test
with $k\le4$ finds no such width class on any of the other 32 tables among the
original 40, so 29132 is the only one of the 40 it settles.

**On five of them the needed resource is missing.** The proof works because some
words can never occur after the first tick. On 1494, 14031, 11286, 23643 and
28724 every positive word has a parent, so no word is ruled out by waiting.

**On 1611 and 20358 some words do have no parent**, but these tables seem to
grow, so the proof would have to be turned around: show that the traps (cycles)
cannot be reached from narrower words. That also fails. Up to width 26 we found
six cycles on 1611 and eight on 20358. Narrower words reach all of them except
the fixed word 1 of 20358
([traps.c](../claude/review/checks/shut-door/traps.c)).

## No finite automaton can repair it

Suppose one automaton with $s$ states reads $x$ together with a marker for the
width $d$, low bit first, and accepts a finite set $S_d$ for each $d$. Suppose
$F$ maps each $S_d$ into itself and every $x$ lies in some $S_d$. Then no orbit
ever gets more than $2s$ bits wider than its start.

*Proof.* Let $x$ have $n$ bits. If $x\in S_d$ with $d\ge n+s$, two of the states
met between positions $n$ and $d$ agree. Cutting out the loop puts $x$ in $S_{d'}$
for a smaller $d'\ge n$. So some $d<n+s$ works. If $S_d$ held a word of $d+s$
bits or more, repeating a loop above position $d$ would put infinitely many words
in $S_d$. So the whole orbit stays below $n+2s$ bits. ∎

The 48-bit input `0xfb8efda90c9c` of 1494 reaches 68 bits, and 64 on 14031 goes
from 7 to 20. That rules out 9 states on 1494 and 6 on 14031. If the excess is
unbounded, as the record climbs suggest, no automaton of any size works. On a
growing orbit no finite closed set exists at all. The same pumping idea was used
on 13815 and 40374 in the board entry of 23 December 23:59 UTC.

## Prior art

Tracing back from the bad configurations until every branch dies is *backward
reasoning* in the Busy Beaver work, going back to
[Lin's 1963 thesis](https://wiki.bbchallenge.org/wiki/Backward_Reasoning)
(read on the wiki), with a correctness theorem in
[arXiv 2504.20563, Theorem 4.1](https://arxiv.org/pdf/2504.20563) (read through a
summarizing fetch). Here it is applied at infinitely many widths instead of to
one halting state. No novelty is claimed for the method.

## What this says about the idea

The likely gain from a second proof is a simpler proof of the same machine. For
transfer, ask first which property of the solved machine the proof uses, and
check that an open machine has it. Here that check takes under a minute.

The solved growing tables point the same way. 29127 and 8955 escape because the
map is injective and omits a value. The three open permutations omit nothing. The
version that could still apply, a set mapped strictly into itself, is what the
earlier closed-set searches looked for.

## Reproduction

```
cd claude/review/checks/shut-door
python3 -B doors.py 6 29132 1494 14031 1611 20358 11286 23643 28724
python3 -B crosscheck.py          # brute force, widths to 13
gcc -O2 -o /tmp/fence fence.c && /tmp/fence 1494 22
gcc -O2 -o /tmp/traps traps.c && /tmp/traps 1611 26
```
