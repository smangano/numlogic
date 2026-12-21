# Can a longest run prove progress on the 15 fast cycling candidates?

20 December 2026 · [Machines](small-machine-arithmetic.md) · [Reproduction](../experiments/SmallMachineRunScreen.py) · [Original proposal](https://github.com/smangano/numlogic/commit/60424e9)

**All four proposed run measures fail on all 15 machines, for every
constant floor.** For each failure a small seed gives an infinite family
of counterexamples to the proposed inequality. The argument uses the
three states of a single scan. It does not decide the orbit of any
unbounded family of seeds.

## What failed

For a machine with tick $F$ and a run length $R$, we asked whether some
fixed integer $K\ge0$ satisfies

$$
R(F(x))\le\max\{K,R(x)-1\}\qquad\text{for every integer } x\ge0.
$$

This asks for a drop above the floor **and** for the region at or below
the floor to be preserved. Even success would leave the dynamics inside
that region to be checked. The proofs for [321](321-zero-runs.md) and
[25902 and 28350](25902-28350-zero-runs.md) do both jobs, with binary
zero-run floors 1, 0 and 0 respectively.

We use the usual digits of a nonnegative integer, counting zeros at the
low end and omitting zeros above the highest nonzero digit. Zero has an
empty word and all its scores are zero.

- $Z$ and $O$ count the longest run of binary zeros and ones respectively.
- $P$ counts the longest run of any one repeated base-four digit. Pair the
  bits starting at the low end. A lone top 1 gives a final digit 1.
- $S(x)=P(\lfloor x/2\rfloor)$ shifts the pairing by one bit.
- To cover the other reading of “digit runs”, we also check each base-four
  digit separately in both pairings. The run of an absent digit has length zero.

## One changed emission

Machines 315 and 321 have the same next states. In state 0 on input 1,
both go to state 2, but 315 emits 0 where 321 emits 1. The very first
emission is discarded. The difference matters each time the scan returns
to state 0. Compare inputs whose base-four expansion is all 1s, or
equivalently alternating bits starting and ending with 1.

| Input | Binary | 321 output | 315 output |
|---:|---:|---:|---:|
| 5 | 101 | 1010 | 1000 |
| 21 | 10101 | 101010 | 100000 |
| 85 | 1010101 | 10101010 | 10000000 |

Both output columns are binary. Set $x_n=(4^n-1)/3$ for $n\ge1$. Both
machines send 1 to 2. Since $x_{n+1}=4x_n+1$ and $x_n$ is odd, the
[integer recurrences](small-machine-arithmetic.md#how-to-read-a-row)
append 10 in binary on 321 and 00 on 315. Induction gives

$$
F_{321}(x_n)=2x_n,\qquad F_{315}(x_n)=2^{2n-1}.
$$

For $n\ge2$ the input has $Z=1$. Machine 321 keeps it at 1. Machine
315 produces $2n-1$ zeros. No fixed floor can absorb these jumps.
This example illustrates why the preservation clause matters.

## The finite observations

For each machine we started at every $0\le x<8192$ and followed the
actual integers without truncating the orbit. The initial value is at
tick zero. “Latest” is the largest tick of first repetition, “Seed” the
least start attaining it and “Period” the largest cycle length seen
over **all** starts. The seed attaining the largest period may differ.

The last four columns give the least floors that pass the one-tick
test **on that sample**. For each score this is the largest output
score among inputs where it did not decrease, or zero if none.

| Code | Latest | Seed | Period | Z | O | P | S |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 315 | 57 | 5461 | 2 | 13 | 12 | 6 | 6 |
| 1494 | 74 | 4872 | 18 | 11 | 14 | 7 | 6 |
| 9450 | 15 | 4098 | 2 | 10 | 12 | 7 | 7 |
| 10134 | 56 | 4697 | 43 | 9 | 14 | 7 | 6 |
| 13814 | 41 | 4398 | 6 | 11 | 13 | 7 | 7 |
| 13815 | 31 | 4117 | 15 | 11 | 14 | 7 | 6 |
| 13820 | 99 | 2304 | 26 | 11 | 13 | 7 | 7 |
| 14031 | 96 | 4104 | 42 | 11 | 13 | 6 | 6 |
| 14247 | 30 | 4612 | 6 | 11 | 13 | 6 | 6 |
| 14252 | 15 | 4096 | 2 | 11 | 12 | 7 | 7 |
| 17262 | 14 | 4096 | 2 | 10 | 14 | 7 | 6 |
| 23649 | 20 | 6400 | 3 | 10 | 13 | 7 | 7 |
| 40338 | 37 | 7168 | 4 | 11 | 12 | 7 | 7 |
| 40374 | 27 | 5138 | 10 | 11 | 14 | 7 | 6 |
| 40554 | 130 | 4608 | 53 | 10 | 12 | 7 | 7 |

The repeat times and periods are finite observations only. The next
argument explains why the large floors give a conclusion at all widths.

## Why four equal output digits suffice

Suppose one input $x$ has a counted output run of length $L=R(F(x))$
with $L\ge4$ and $L\ge R(x)$. We can repeat part of the scan to make
$L$ arbitrarily large while preserving the inequality $R(F(x))\ge R(x)$
on the modified inputs.

Let $w$ be the number of bits per digit (1 or 2), $o$ the number of low
bits omitted (0 or 1), and $i$ the first digit of the output run, counting
from zero at the low end. The machine reads low bits first. Record its
state after reading each of the following four numbers of input bits.

$$
o+w(i+1),\quad o+w(i+2),\quad o+w(i+3),\quad o+w(i+4).
$$

1. **Same state.** There are only three states. At two cuts $a<b$ the
   states coincide. Repeating the input block $[a,b)$ repeats its emissions
   and leaves the remaining scan, including the zero tail, unchanged.
2. **Output.** The first emission is discarded. The copied output block
   therefore occupies $[a-1,b-1)$, inside the chosen run. It may start
   between the two bits of a digit. Its length is a multiple of $w$, so
   copying it preserves the phase of the periodic bit pattern. Each copy
   extends the run by $d=(b-a)/w$ digits. If the digit is zero, the higher
   nonzero digit that made it count is still present.
3. **Input.** Both cuts are aligned with input digit boundaries. Insert
   the copies before the original block. Any input run grows by at most
   the number of inserted digits, since deleting those digits from a
   homogeneous run leaves a homogeneous run or nothing. This works even
   if the block ends in padding, because the original top digit is still
   present after the insertion. A block starting entirely in padding
   would copy only zeros and could not produce the growing output in step 2.

After $r$ extra copies the output score is at least $L+rd$ and the
input score is at most $R(x)+rd$. Choose $r$ so $L+rd>K$. This contradicts
the proposed inequality for any $K$. The copies vary the **seed**.
They give no evidence that a single orbit escapes.

This is the standard finite-state loop argument applied to a run within
one scan. Compare mathlib's [evalFrom_split and evalFrom_of_pow](https://github.com/leanprover-community/mathlib4/blob/04958f34a63780af8d46fd73b06d781d9dfabf60/Mathlib/Computability/DFA.lean#L128-L180).
The alignment and run comparison above are a written argument. No Lean
formalization of this screen is claimed.

## Reproducible witnesses

Each number below is the least **seed** with output score at least four
and no decrease. The last eight columns target a single digit at a time.
For example, P2 counts a run of base-four 2s in the usual pairing and S2
counts it after omitting one bit. Every numerical cell is covered by the
argument above.

| Code | Z | O | P | S | P0 | P1 | P2 | P3 | S0 | S1 | S2 | S3 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 315 | 21 | 10 | 170 | 340 | 341 | cap | cap | 170 | 341 | cap | cap | 340 |
| 1494 | 35 | 9 | 73 | 146 | 512 | 509 | 508 | 73 | 1024 | 1009 | 1016 | 146 |
| 9450 | 67 | 30 | 34 | 68 | 512 | 34 | 68 | 510 | 1024 | 68 | 136 | 1017 |
| 10134 | 133 | 9 | 73 | 146 | 512 | 102 | 204 | 73 | 1024 | 204 | 408 | 146 |
| 13814 | 33 | 14 | 35 | 68 | 513 | 35 | 69 | 254 | 1024 | 68 | 136 | 510 |
| 13815 | 33 | 4 | 74 | 147 | 513 | 504 | 509 | 74 | 1024 | 1010 | 1016 | 147 |
| 13820 | 33 | 14 | 35 | 68 | 513 | 35 | 69 | 254 | 1024 | 68 | 136 | 510 |
| 14031 | 33 | 4 | 147 | 147 | 513 | 504 | 509 | 147 | 1024 | 1019 | 1016 | 147 |
| 14247 | 33 | 4 | 147 | 147 | 513 | 504 | 509 | 147 | 1024 | 1020 | 1016 | 147 |
| 14252 | 33 | 28 | 35 | 68 | 513 | 35 | 69 | 508 | 1024 | 68 | 136 | 1020 |
| 17262 | 67 | 7 | 73 | 146 | 512 | 213 | 1450 | 73 | 1024 | 426 | 341 | 146 |
| 23649 | 67 | 10 | 85 | 85 | 512 | 172 | 85 | 170 | 1024 | 85 | 684 | 340 |
| 40338 | 35 | 29 | 34 | 68 | 512 | 34 | 68 | 1018 | 1024 | 68 | 136 | 509 |
| 40374 | 35 | 9 | 73 | 146 | 512 | 510 | 508 | 73 | 1024 | 1009 | 1016 | 146 |
| 40554 | 67 | 29 | 34 | 68 | 512 | 34 | 68 | 510 | 1024 | 68 | 136 | 509 |

**The four caps on 315.** For a run of three 1s or three 2s the scan
would have to emit 101010 or 010101 in scan order. Start with all three
possible states. For each required bit keep all destinations of edges
emitting that bit. Both sets become empty by the sixth bit. This works
anywhere, in either pairing. So those four output scores are at most two.
Seeds 100, 17, 49 and 140 respectively attain a nondecreasing score of
two for P1, P2, S1 and S2, making the floor sharp. The bound holds on
the entire image after just one tick. The powers of two above show that
this image is still unbounded.

## Reproduction and decision

Run from the repository root with Python 3.

~~~sh
python3 -B experiments/SmallMachineRunScreen.py
~~~

The script derives the 15 codes from the original 24, checks the three
previously proved zero-run controls over the sample, recomputes both
tables, checks the repeated states and replays insertions of 1, 5 and
41 copies as indexing checks. The all-width conclusion comes from the
loop argument. The script checks the four caps by exhausting possible
emissions from every state.

Stop this screen here. None of these single run lengths supplies the
previous convergence proof. At the time of the screen all 15 questions
were open. A later [zero-position proof](17262-zero-positions.md) settles
17262. A test that only requires a drop when the **input** score is large,
a comparison over several ticks, or a combination of scores would be a
different question.
